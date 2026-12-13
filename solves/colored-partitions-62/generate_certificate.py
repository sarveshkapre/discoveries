"""Generate independent bounded kernel checks for the truncated product."""

from pathlib import Path

PRIME = 16843
MODULUS = PRIME ** 4
BLOCK_SIZE = 256
HERE = Path(__file__).resolve().parent


def step(state, a):
    constant, linear, quadratic, cubic = state
    return tuple(x % MODULUS for x in (
        a * constant,
        constant + a * linear,
        linear + a * quadratic,
        quadratic + a * cubic,
    ))


def lean_state(state):
    return "⟨" + ", ".join(map(str, state)) + "⟩"


def main():
    lines = [
        "import WolstenholmeScan",
        "",
        "namespace WolstenholmeScan",
        "",
        "/-! Integer certificates. Each block is checked by the Lean kernel. -/",
        "",
        "def prime : ℕ := 16843",
        "def modulus : ℕ := prime^4",
        "",
        "def initial : State := ⟨1, 0, 0, 0⟩",
        "",
    ]
    state = (1, 0, 0, 0)
    certificates = []
    for index, start in enumerate(range(1, PRIME, BLOCK_SIZE)):
        count = min(BLOCK_SIZE, PRIME - start)
        before = state
        for a in range(start, start + count):
            state = step(state, a)
        name = f"block{index}"
        certificates.append((name, start, count))
        lines += [
            "set_option maxRecDepth 8192 in",
            f"private theorem {name} : runFrom modulus {start} {count}",
            f"    {lean_state(before)} = {lean_state(state)} := by decide +kernel",
            "",
        ]
    lines += [
        "def final : State := " + lean_state(state),
        "",
        "theorem scan_certificate : runFrom modulus 1 (prime-1) initial = final := by",
        "  change runFrom modulus 1 16842 _ = _",
    ]
    for i, (name, start, count) in enumerate(certificates):
        if i + 1 < len(certificates):
            remaining = PRIME - start - count
            lines += [
                f"  rw [show {PRIME-start} = {count}+{remaining} by decide, run_add]",
                f"  rw [show {start}+{count} = {start+count} by decide]",
            ]
        before = "initial" if i == 0 else "_"
        if i == 0:
            lines += ["  unfold initial"]
        lines += [f"  rw [{name}]"]
    lines += ["  rfl", "", "end WolstenholmeScan", ""]
    (HERE / "WolstenholmeCertificate.lean").write_text("\n".join(lines))
    print("final four coefficients modulo p^4:", state)


if __name__ == "__main__":
    main()
