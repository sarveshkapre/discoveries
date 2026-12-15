//! Enumerate the bounded 60-prime sector of Erdos problem 307.
//! Exact reciprocal comparisons. No preliminary Jacobi filter is required.
//! Verify the global tail cutoff before the signature lookup in every family.

use std::cmp::Ordering;

const LIMB_BASE: u128 = 1_000_000_000;
const SIEVE_LIMIT: usize = 113_698_668;

#[derive(Clone, Debug, Eq, PartialEq)]
struct BigNat(Vec<u32>);

impl BigNat {
    fn zero() -> Self {
        Self(vec![0])
    }

    fn one() -> Self {
        Self(vec![1])
    }

    fn normalize(&mut self) {
        while self.0.len() > 1 && self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn add(&self, other: &Self) -> Self {
        let size = self.0.len().max(other.0.len());
        let mut result = Vec::with_capacity(size + 1);
        let mut carry = 0u128;
        for index in 0..size {
            let value = self.0.get(index).copied().unwrap_or(0) as u128
                + other.0.get(index).copied().unwrap_or(0) as u128
                + carry;
            result.push((value % LIMB_BASE) as u32);
            carry = value / LIMB_BASE;
        }
        if carry != 0 {
            result.push(carry as u32);
        }
        Self(result)
    }

    fn sub(&self, other: &Self) -> Self {
        assert!(self >= other, "negative BigNat subtraction");
        let mut result = self.0.clone();
        let mut borrow = 0i128;
        for (index, limb) in result.iter_mut().enumerate() {
            let value = *limb as i128
                - other.0.get(index).copied().unwrap_or(0) as i128
                - borrow;
            if value < 0 {
                *limb = (value + LIMB_BASE as i128) as u32;
                borrow = 1;
            } else {
                *limb = value as u32;
                borrow = 0;
            }
        }
        assert_eq!(borrow, 0);
        let mut output = Self(result);
        output.normalize();
        output
    }

    fn mul_u64(&self, multiplier: u64) -> Self {
        if multiplier == 0 {
            return Self::zero();
        }
        let mut result = Vec::with_capacity(self.0.len() + 2);
        let mut carry = 0u128;
        for &limb in &self.0 {
            let value = limb as u128 * multiplier as u128 + carry;
            result.push((value % LIMB_BASE) as u32);
            carry = value / LIMB_BASE;
        }
        while carry != 0 {
            result.push((carry % LIMB_BASE) as u32);
            carry /= LIMB_BASE;
        }
        Self(result)
    }

    fn div_exact_u64(&self, divisor: u64) -> Self {
        let mut quotient = vec![0u32; self.0.len()];
        let mut remainder = 0u128;
        for index in (0..self.0.len()).rev() {
            let value = remainder * LIMB_BASE + self.0[index] as u128;
            quotient[index] = (value / divisor as u128) as u32;
            remainder = value % divisor as u128;
        }
        assert_eq!(remainder, 0);
        let mut result = Self(quotient);
        result.normalize();
        result
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn primes_through(limit: usize) -> Vec<u32> {
    let mut sieve = vec![true; limit + 1];
    sieve[0] = false;
    sieve[1] = false;
    for prime in 2..=limit {
        if prime > limit / prime { break; }
        if sieve[prime] {
            for multiple in (prime * prime..=limit).step_by(prime) {
                sieve[multiple] = false;
            }
        }
    }
    sieve
        .into_iter()
        .enumerate()
        .filter_map(|(value, prime)| prime.then_some(value as u32))
        .collect()
}

fn residue_tables(moduli: &[u32]) -> Vec<Vec<bool>> {
    moduli
        .iter()
        .map(|&modulus| {
            let mut table = vec![false; modulus as usize];
            for value in 1..modulus {
                table[(value as u64 * value as u64 % modulus as u64) as usize] = true;
            }
            table
        })
        .collect()
}

fn signature(value: u32, moduli: &[u32], tables: &[Vec<bool>], skip_equal: bool) -> u32 {
    let mut result = 0u32;
    for (index, &modulus) in moduli.iter().enumerate() {
        if skip_equal && value == modulus {
            continue;
        }
        let residue = value % modulus;
        assert_ne!(residue, 0);
        if !tables[index][residue as usize] {
            result |= 1u32 << index;
        }
    }
    result
}

fn mod_pow(mut base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = (result as u128 * base as u128 % modulus as u128) as u64;
        }
        base = (base as u128 * base as u128 % modulus as u128) as u64;
        exponent >>= 1;
    }
    result
}

fn first_qr_failure(mask: u128, q: u32, p: u32, base_primes: &[u32]) -> u32 {
    let mut values: Vec<u32> = base_primes
        .iter()
        .enumerate()
        .filter_map(|(index, &prime)| ((mask >> index) & 1 == 1).then_some(prime))
        .collect();
    values.extend([q, p]);
    assert_eq!(values.len(), 60);
    for &modulus in &values {
        if modulus == 2 {
            continue;
        }
        let mut cofactor = 1u64;
        for &value in &values {
            if value != modulus {
                cofactor = cofactor * (value % modulus) as u64 % modulus as u64;
            }
        }
        if mod_pow(cofactor, (modulus as u64 - 1) / 2, modulus as u64) != 1 {
            return modulus;
        }
    }
    0
}

#[derive(Default)]
struct Counts {
    mass_bases: u64,
    tail_bases: u64,
    tail_families: u64,
    largest_q: u32,
    p_ceiling: u64,
    max_family: (u128,u32),
    empty_buckets: u64,
    bucket_entries: u64,
    ordered_matches: u64,
    mass_matches: u64,
    full_qr_matches: u64,
}

struct Context {
    base_primes: Vec<u32>,
    all_primes: Vec<u32>,
    indexed: Vec<(u32, u32)>,
    forced_odd: Vec<u32>,
    tables: Vec<Vec<bool>>,
    factor_signatures: Vec<u32>,
    common_denominator: BigNat,
    twice_denominator: BigNat,
    weights: Vec<BigNat>,
    prefix: Vec<BigNat>,
    counts: Counts,
    candidates: Vec<(u128, u32, u32, u32)>,
}

impl Context {
    #[allow(clippy::too_many_arguments)]
    fn visit(
        &mut self,
        maximum_index: usize,
        threshold: &BigNat,
        position: usize,
        needed: usize,
        total: &BigNat,
        base_signature: u32,
        mask: u128,
        contains_two: bool,
    ) {
        if needed == 0 {
            if total <= threshold {
                return;
            }
            self.counts.mass_bases += 1;
            let maximum = self.base_primes[maximum_index];
            let full_mask = mask | (1u128 << maximum_index);
            assert_eq!(full_mask & ((1u128 << 27) - 1), (1u128 << 27) - 1);
            assert!(contains_two);
            let full_signature = base_signature ^ self.factor_signatures[maximum_index];
            let base_sum = total.add(&self.weights[maximum_index]);
            let deficit = self.twice_denominator.sub(&base_sum);

            let mut low = self.all_primes.partition_point(|&prime| prime <= maximum);
            let mut high = self.all_primes.len();
            while low < high {
                let middle = (low + high) / 2;
                if deficit.mul_u64(self.all_primes[middle] as u64) > self.common_denominator {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            let mut q_index = low;
            let mut base_counted = false;
            loop {
                let q = self.all_primes[q_index];
                let q_deficit = deficit.mul_u64(q as u64);
                if q_deficit >= self.twice_denominator {
                    break;
                }
                let epsilon = q_deficit.sub(&self.common_denominator);
                let next_p = self.all_primes[q_index + 1];
                let cutoff = self.common_denominator.mul_u64(q as u64);
                if epsilon.mul_u64(next_p as u64) >= cutoff {
                    break;
                }
                if !base_counted {
                    self.counts.tail_bases += 1;
                    base_counted = true;
                }
                self.counts.tail_families += 1;
                // For fixed W and q, an admissible p must satisfy
                // p * epsilon < cutoff. Locate the exact global maximum of
                // the integer bound using comparisons, even for empty buckets.
                self.counts.largest_q = self.counts.largest_q.max(q);
                if epsilon.mul_u64(self.counts.p_ceiling + 1) < cutoff {
                    let (mut a, mut b) = (self.counts.p_ceiling + 1, 1u64 << 50);
                    assert!(epsilon.mul_u64(b) >= cutoff);
                    while b - a > 1 {
                        let mid = (a+b)/2;
                        if epsilon.mul_u64(mid) < cutoff { a = mid; } else { b = mid; }
                    }
                    self.counts.p_ceiling = a;
                    self.counts.max_family = (full_mask,q);
                }
                assert!(self.counts.p_ceiling <= SIEVE_LIMIT as u64);
                let target = full_signature ^ signature(q, &self.forced_odd, &self.tables, false);
                let first = self.indexed.partition_point(|&(sig, _)| sig < target);
                if first == self.indexed.len() || self.indexed[first].0 != target {
                    self.counts.empty_buckets += 1;
                    q_index += 1;
                    continue;
                }
                let last = first
                    + self.indexed[first..].partition_point(|&(sig, _)| sig == target);
                self.counts.bucket_entries += (last - first) as u64;
                for index in first..last {
                    let p = self.indexed[index].1;
                    if p <= q {
                        continue;
                    }
                    self.counts.ordered_matches += 1;
                    if epsilon.mul_u64(p as u64) >= cutoff {
                        continue;
                    }
                    self.counts.mass_matches += 1;
                    let failure = first_qr_failure(full_mask, q, p, &self.base_primes);
                    if failure == 0 {
                        self.counts.full_qr_matches += 1;
                    }
                    self.candidates.push((full_mask, q, p, failure));
                }
                q_index += 1;
            }
            return;
        }

        if maximum_index - position < needed {
            return;
        }
        let maximum_addition = self.prefix[position + needed].sub(&self.prefix[position]);
        if total.add(&maximum_addition) <= *threshold {
            return;
        }

        // Look at exclusions first. The Python traversal uses increasing tuples.
        self.visit(
            maximum_index,
            threshold,
            position + 1,
            needed,
            total,
            base_signature,
            mask,
            contains_two,
        );
        let selected = self.base_primes[position];
        let next_total = total.add(&self.weights[position]);
        self.visit(
            maximum_index,
            threshold,
            position + 1,
            needed - 1,
            &next_total,
            base_signature ^ self.factor_signatures[position],
            mask | (1u128 << position),
            contains_two || selected == 2,
        );
    }
}

fn main() {
    let base_primes = primes_through(601);
    assert_eq!(base_primes.len(), 110);
    let forced_odd = base_primes[1..27].to_vec();
    assert_eq!((forced_odd[0], forced_odd[25]), (3, 103));
    let tables = residue_tables(&forced_odd);
    let factor_signatures: Vec<u32> = base_primes
        .iter()
        .map(|&prime| signature(prime, &forced_odd, &tables, true))
        .collect();

    println!("sieving primes through {SIEVE_LIMIT}");
    let all_primes = primes_through(SIEVE_LIMIT);
    let first_tail = all_primes.partition_point(|&prime| prime < 277);
    let mut indexed: Vec<(u32, u32)> = all_primes[first_tail..]
        .iter()
        .map(|&prime| (signature(prime, &forced_odd, &tables, false), prime))
        .collect();
    indexed.sort_unstable();
    println!("indexed tail primes: {}", indexed.len());

    let common_denominator = base_primes
        .iter()
        .fold(BigNat::one(), |value, &prime| value.mul_u64(prime as u64));
    let weights: Vec<BigNat> = base_primes
        .iter()
        .map(|&prime| common_denominator.div_exact_u64(prime as u64))
        .collect();
    let mut prefix = vec![BigNat::zero()];
    for weight in &weights {
        prefix.push(prefix.last().unwrap().add(weight));
    }
    let twice_denominator = common_denominator.mul_u64(2);
    let mut context = Context {
        base_primes,
        all_primes,
        indexed,
        forced_odd,
        tables,
        factor_signatures,
        common_denominator,
        twice_denominator,
        weights,
        prefix,
        counts: Counts::default(),
        candidates: Vec::new(),
    };

    assert_eq!(context.base_primes[57],271);
    assert_eq!(context.all_primes[58],277);
    // Three times the reciprocal of the first excluded prime is too small.
    let gap57 = context.twice_denominator.sub(&context.prefix[57]);
    let gap58 = context.twice_denominator.sub(&context.prefix[58]);
    assert_eq!(context.all_primes[110],607);
    assert!(gap57.mul_u64(607) >= context.common_denominator.mul_u64(3));
    assert!(gap58.mul_u64(1588) >= context.twice_denominator);
    for maximum_index in (57..context.base_primes.len()).rev() {
        let threshold = context
            .twice_denominator
            .sub(&context.weights[maximum_index].mul_u64(3));
        context.visit(
            maximum_index,
            &threshold,
            0,
            57,
            &BigNat::zero(),
            0,
            0,
            false,
        );
    }

    context.candidates.sort_unstable();
    let counts = &context.counts;
    let (mask,q0) = counts.max_family;
    println!("largest q: {}, integer p ceiling: {}, reached for {mask:028x}:{q0}", counts.largest_q, counts.p_ceiling);
    println!("mass-feasible bases: {}", counts.mass_bases);
    println!("bases admitting prime tails: {}", counts.tail_bases);
    println!("bounded prime-tail families: {}", counts.tail_families);
    println!("ordered matches: {}", counts.ordered_matches);
    println!("empty forced-signature buckets: {}", counts.empty_buckets);
    println!("signature bucket entries: {}", counts.bucket_entries);
    println!("matches inside exact mass bound: {}", counts.mass_matches);
    for (mask, q, p, failure) in &context.candidates {
        println!("candidate {mask:028x}:{q}:{p} qr_failure={failure}");
    }
    println!("full-union QR matches: {}", counts.full_qr_matches);
    assert_eq!(counts.mass_bases, 2_781_524);
    assert_eq!(counts.tail_bases, 2_187_973);
    assert_eq!(counts.tail_families, 17_008_215);
    assert_eq!(counts.bucket_entries, 1_647_781);
    assert_eq!(counts.ordered_matches, 1_647_778);
    assert_eq!(counts.mass_matches, 8);
    assert_eq!(counts.full_qr_matches, 0);
    assert_eq!(counts.largest_q, 1579);
    assert_eq!(counts.p_ceiling, 113_698_668);
    assert_eq!(context.all_primes.last(), Some(&113_698_667));
}
