import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic

/-!
# Doubling antidiagonals of the even Conant lattice (A337621)

The equations in `Lattice` are the even-generation weaving rules of
M. Douglas McIlroy, Dartmouth TR2023-1003, equations (1), (3), (5), (6).
Odd verticals are woven before odd horizontals. A finite certificate
proves a local interpolation property at every scale.
-/

namespace Conant

/-- The two edge indicators and their binary subdivision equations.
The point (x,y) refers to the starts of the up and right unit edges. -/
structure Lattice where
  v : ℕ → ℕ → Bool
  h : ℕ → ℕ → Bool
  v0 : v 0 0 = true
  h0 : h 0 0 = true
  ve (x y : ℕ) : v (2*x) (2*y) = v x y
  vr (x y : ℕ) : v x (2*y+1) = v x (2*y)
  he (x y : ℕ) : h (2*x) (2*y) = h x y
  hr (x y : ℕ) : h (2*x+1) (2*y) = h x y
  vb (x : ℕ) : v (2*x+1) 0 = h x 0
  vs (x y : ℕ) : v (2*x+1) (2*(y+1)) = xor (v (2*x+1) (2*y)) (h x (y+1))
  hl (y : ℕ) : h 0 (2*y+1) = v 0 y
  hs (x y : ℕ) : h (x+1) (2*y+1) = xor (h x (2*y+1)) (v (x+1) (2*y+1))

def Lattice.blank (g : Lattice) (x y : ℕ) : Prop := g.v x y = false ∧ g.h x y = false

/- The companion script generates the following tables. Each row is a
low-to-high fixed-width field. All table entries are checked below. -/
private def joinWords (words : List ℕ) := words.foldl (fun v w => (v <<< 320) + w) 0

-- BEGIN TABLES
private def outputs : ℕ := joinWords [
  0x00000000000000000000000000000000000000032fb5ffbe6e8e82bf1b7df1d46ea0a7d1bd5bb77f]
private def transitions : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000000000003040b0e,
  0x37012a03044bbe5e85f3d1221dc6070c0cb144ca4d3321aa8129902422a1f4746fdccc8141dc630a,
  0x0bc7126c3ad144ceb03284bbd593e2ce30a1aa82245f3e0a4c0cd3064b178025dbb3045a914689ca,
  0x9126dd9a2264797070c83658d64981ad5cb45e61f168109db2583154c79096b21301020060882e2b,
  0x0ca4b58ae2ca58ae4a13320bc71aadca922a08a836216c658322c42b0c63681090243698d4114106,
  0x2e1aac5a1802502046fc58a0a7989c2241f3d78256bb366cd2d46e9cb80adc8361ad459858d55340,
  0xa780b3224088536996b20a4d8b05e8488522448910a1082e366d69a58ad52930a0b2736992a44688,
  0x5a1122101f1478e9c3620d063260b962a08a000a4c812224078e1a3058a12203860a100800608080]
private def centers : ℕ := joinWords [
  0x000000000000000000000000000000000000000000000000000000028126df260aa0b98565021e32,
  0x10dc91a29d932224dad5ef859918340ac72d48882039fac5444d9b802498d561169b583061022406,
  0xb58081d917c24f2c50f42ac547882d1a456491479d910a6d5ac6a6203b6af82bb160429012ee3182,
  0x654a0a591504030595a3224481196289949a65aa816dc4a640908a87d1cc282cb15a372e5a915030,
  0x41e366c00858d662372ad2d08c60bc7226d69b4b0d64f144d8427285e91203cda64a0c81b086140b,
  0x1279f1b593e2ce147600980a140811010130af80cd325c51e3a5619480ecc116aa449b7668893226,
  0x4bc36c61635928c58d5914c196ad080530f8b110a1088a325ddb21a2c281000482c18aa63c84b590,
  0x9808100d562c891224482e3654a4b46e652c9284cc82f1c6ab72a4298506d30a3c6c4020021aa850,
  0x0444634b0645885618c6d02120486cd410831723443558b4228f1d3620340128103f16284200a798,
  0x9c22f9ebc12b5d9b5a6d1ba72e0a940addb0d6a2cc2c6aa9a053c0599120442890e6d32d640c0800,
  0xac58105e8488522448855c6cdad34b15aa521499120346091018118505939b4c95223442d0891080,
  0xf8a3c74e1b1068319305cb1504500052640911203c705080c1001a3058a12203860a100800608080]
private def east : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000001118a191b6a62319587c28530,
  0x14dcc209a3851041fcc4cc9411583122b52b089b30591bf9800da837002b71a1452b36b26a410448,
  0x0d36950982f0051e22f9a9e66148bd18450bd0829491222562b8c1142858009bb8e02132911dda61,
  0x4223043c714899f3960910097130340546284e6b55015b896c81a9168f931848a16288ea46b522b0,
  0x485366c09b50b1ca850b254077423170c243bf980cdac9e28ec04264b88227d09b7a9922b1410c21,
  0x201571b56b10c59f395c01261a8936a238526f9f013058c8a2e4cacd86ed31882e510952ec885264,
  0x4783206542c4f0db2250a24881ae4c355e01f112215a84264a5bb19121320201821581550c793169,
  0x012390401a8012e84c9710564c914872e2ab9525d19705e40d8ee498430a0da61478d95282469122,
  0xb8dad506d62d8a20ac6190e03640ad09a150462b46886a1161052e3c6cd2b8085023402c4c41014f,
  0xb18491f1078f569b346c4a376e5d3810148371ad85bf58295350ad00b522608900a78db35a999012,
  0x64988008bd71122c08912084d855a6d61a5420293224068c121c18430b8b28369d2ab46a45a21285,
  0x0261490e9e3670d08327cb982a58a080a1881322487820a10181203470b18245070414001080c001]
private def north : ℕ := joinWords [
  0x0000000000000000000000000000000000000000000000000000000294a808cd7ca4caa8e55ebe8a,
  0x59a2c923203222d501b62bd1cc7b2428b46c80b49a4070b584659198aa3978f18da01628a8503346,
  0x369b020202251f3e0085d9058ed99b5b2c5ac92620007cd1dbb32d62c03045f4046148054a2442a6,
  0x458a9776b2045286191640442b9872508a2714cc81b18a4d129902422a1aa8302d09646359019669,
  0xa4752e41007d1df9a46f8dcaa094c28232cd9136b5dc62f1c9b047110b9984501f363c1b97a95223,
  0x4ad88a07cf564f5a2a2ce3a01428967603b764429398656bb1458b953a24a4b3089a91126dcbe033,
  0x4c978651dbb58591c920b1ac530d429038bcc2976688ad3a660422e34585080c29024b063160f212,
  0xa982602d643501122441822268ac3348d59058ae2ca33224a11aac81496e5c178ee548604023b450,
  0x1540836f8b2c186969587162408404da68c2821a823170d5631b0a409041d390048646fe58976c82,
  0x9e404483138f04803604d2d46e8d157cf5bad7635a906cb1a8b3014f397044814124429b4c1c1821,
  0x61498562c17a1404488b084489b364172c56417110ab4d2a522032a6861401666d3164e8d1254824,
  0x42d6428f01006c41d3864c1a0c5410b42149a03e44810243c7022e5868c280048816282840e18182]
private def leftAxis : ℕ := joinWords [
  0x0000000000000000000000000000000000000000000000000000000010000000000000a0a0000505]
private def bottomAxis : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000000000000010033]
private def link0 : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000000b70a47f4a8af,
  0x064b71b4713385f054881d4151fd840e42d47859144291fcd43852a0c4750d4393bcd14690514495,
  0x13c474c4d1328511fc7f4e02916439338153507f344350d44f1444f0e5054e091478514a829220d1,
  0x2dd28064d13288813cd40e451345840b488478510647f338d1414714e11e4152a0651e0c4ef0644f,
  0x0a51e594711646517c2d3455f245381c469338a41445113c5162c2d1645f6f875414b70c5110a4af,
  0x244a7144b74a97a1c4b71a4d1338a44691a414512dc35254881fc7f5a49534505674a4468ce2adde,
  0x594711b57a1447f3507f2ad59345c60b459395514689b4a05113c4b1fcaf2ac0c13c7f054712dc31,
  0x0a4884a87f345c657dc30b4854e0294e0b72dc9525538244590652a3bdbe1d46d0b488214655645f,
  0x4e11e1c451414c60a47f4787a14459144751b55943c7134505610a40c4393455f1c4754150213c19,
  0x1c52a1a451064151442d1d46d478f40e431064ef5a4ef13cd10d4ca67526544d43d0294e09124439,
  0x33831144511445113cd81fc6517d8b2911a61cd16109b1d57e1b57a0e4ce468c6064712dc7f2bc2d,
  0x2207f2543e5a495414b72dcef255651e8d10d55f570655643543d385449129c7f1e94d05435360a4,
  0x284393383126c2d220851fc952ed380a491245310c42d25491064883a4811452a4a1260a4d44787f,
  0x3507f290f9469161945f0651143c39414311c4d1414ca40819220ef3f45113c51064290847f2bcd4,
  0x3d00c3bc5c064e93944f3849b1441914451144193607f1fcd41e8d1338ca318191645113c390d429,
  0x254bb0f8712dc692d07f2bcab29ca42843126c29254912382d220852047f0947a074751c46d1a465,
  0x0205f170191644f1505113c4b11c190540c0f8100e4350c42d0a4250841d06415010100300801000]
private def link1 : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000000510a8b3804b0,
  0x4046676c7233dd10585a4041612dab0e88c7c45a56c982cd99232017a443585777953978ccf1444b,
  0x405bb46d067f5da12cb32c1361682142c167e8a52c16151dcc56c430e90b2c0a8714665ed3622596,
  0x14529405964985a10d205dc514e585388896c45110c2633d397d00d419a833da63b5a468da23b5a0,
  0x0a9f11ecf22255b7b0e2659a4655963792933c2656d5b634523b8e2225ec7a8ed6d0667a41648d96,
  0x2a0e1198515ed2a3c8667950633cb35cde342c66145610985a12c4b3b84b418cf45cb358ccf73592,
  0x1ec0d76d7b76826078b32b0092c161244892093653c721a95b10dd1294b0734f2730a55280d19940,
  0x2605a4f44b4e5617155d2452a4e536658661982612d064b45a3b52a4a4fe405bb5fc895ec5218db8,
  0x2c1a43c8666d172260266c47b1445a148431200936472418cf6ac4b4243a419a860c1a42d7240501,
  0x379a64a45110c16198e23b4ea3d5a45dda33b4f03b9a268139584f66797748d993d4986599538592,
  0x42c8f56cdc148da634d9294521305d12cd2621396158310d7f1217b5dd0b5cd723b40d198b32c08c,
  0x2242612c631742642c51144b612cd258cb0584f55755b18d57514b04d8a8384a553ccb52947514a5,
  0x2883a42d40270e22253d0984b1e1394d8923851b23c2e0992d0685a1b8e6148864a43a48d203d44b,
  0x1e04b0991b1ed171447f068163642142d092710633c2231d011686a3f86610c6610c983d8262c01e,
  0x3d4f23c0ee3b4ea39858388de37043144da14443364a512cd5348b033ccb31c1a1685210c3a0d82a,
  0x0981e0240d198b6180b32c0ac2a0a528832270980989223c8c224862082612c7b1e01a1c86e1a866,
  0x18c601741a168581545210c4c1201a0580d024010e8360c82e0a8260881e06816014010340901401]
private def link2 : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000002042653c145e7,
  0x452041bcb97ec61729f8609b97d4cc5e02f4d1f0145b24f0ad38c5327d828017804d7527de26c1e0,
  0x7e4497f975330517644d550bf7543b7ed4b2b53c5d548184136c1f95046f4e9344d0531442b7e162,
  0x6fc1b4b049331ba7d8ad30db65d4cc4c06b4d1b0451f56b5ad1bd035513469c514513427c1311413,
  0x26493240b97c1b91856d6b5604d1545c46b6443714c5104cfc5593006d48159821bd7c0cde80ade7,
  0x24ca914d7c144b740cb71ad755d43727c33789b05bcc17816c5ad6b0f568589664c0c127d622b5df,
  0x775c869cb7145d92b44d2b55a6b5d75b5d539d9b27dd306cfc7484d4f1ce2b4410196b729c85f09f,
  0x2653e1453c589c7581c423417551c14e9bf2dcb54bd3a4d12c4b05104c566086f235ba05db96b861,
  0x4e8935c5b669c9d6c84d24c7c3f1146c0761bdae559716b50c3303727d781256040d8269d0304c45,
  0x1cc531acfc4b0671448d1d86f4d1500ec3306c130440604c49184cc0bd2766d21540bf550934d0c3,
  0x6443314c51144510183d13467185563049f62449330c8609801bd7c5e1750ccc8115715bd6b5b96d,
  0x5b16b2f4ba0f568598b82dc132d4901f1620dd6050467568615595454934540801f14e52d48044c1,
  0x50d41124333202f4f8174f0962f13a4913424d3227d304bc934b08a3ac8314c51115274912124c80,
  0x2b4803051c27d1819c6145112440c34303340c491bccc40c1b1ac133fcfc3e8511142b08c4d3acad,
  0x2a40e0180206ceb39c1338cdf14c1b14c511441b0444d134ad1f049124cc320451145104cc3304bf,
  0x2f4bc2e8b92e06b2d4802c4ad2a43728c9f27499258932408d2281720c8009c7c07c761cc6f1ac67,
  0x028610081b06c13158530184d1244510c410fc3d0ec370cc2f0ac2708c1f06c1704c110380a01802]
private def link3 : ℕ := joinWords [
  0x00000000000000000000000000000000000000000000000000000000000000000001157ca0236cb2,
  0x7fc681c1d44ed5844da56f5135a9046aa036a52b7bdb3808ae10087590fb29979685e4281ac7856a,
  0x7fdbc671764118e1f9d855553695fc59d8c2b9d073dd0139a172daf509072c8aa4d57d3e5371ddc0,
  0x784506f5bc7dd2b6bcd6475e1791867b81c4d5e16bcbe6b1ac1c1f3435a97918e6959459014315a1,
  0x7c92e1f4f322dcb560e465d944d597380506b02863def0518c00dee071ed7ad2b3b17d5d18c495c0,
  0x47d945f4533e451798f93c576790385903443570785442f9a55a96a00c7e59d3b464c25913b35993,
  0x641c9770f963828081d82b80b555447587721137281d41b14c3ed58741cf359b73c54472dc95f4a0,
  0x268c56393c4eca64d55e708536b153701703e4621f9676a52b4ac51194576f5bc6048b5f5133904e,
  0x2c9336dd706d49e6cc622507d455a544daf1284000c74435ac4107e34daa41da93248b5d90840100,
  0x380dd141153ed8c3e464694ec2a9336717416da104807684d035d8667d9c4959a47d9865c9465193,
  0x4359063d8e110db01c0335d8c1385e5a8d3628d0618c93ed811297d5e5765d108314425c0c255440,
  0x1dcbe5a8641782859d1514414134d3590b2298aa5794c191581795554caa4cca6280cd5314951944,
  0x3014241c344213f118dd25d3c1e53b4dd354cd1d1f5190a12e22d2b1c0e8060db1943c4952247c7e,
  0x1e47e2f91d1f5194544d1dd130490e4350a42107341043246c16d0015c683ecf9194f83dc6212820,
  0x2a8f33c40316cec3a014390e03745014cdb14450048d7134d634c4a340cd3244631444194c4308c0,
  0x2f82002c0f1a007188382c8ae2a8a60b0a02789a25c941f40b22c87210281f87d1e4771d0701b068,
  0x190621781c16c1415c181404e1284611042100030f0380d0300b02809020070180501203c0b01c03]
-- END TABLES

private def fieldAt (table width index : ℕ) : ℕ :=
  (table >>> (width * index)) % 2 ^ width

/-- Binary digits are read most significant first. Column i+2j appends i,j. -/
def step (s t : ℕ) := fieldAt transitions 7 (4*s + t)

def up (s : ℕ) := (fieldAt outputs 2 s % 2 == 1)
def right (s : ℕ) := (fieldAt outputs 2 s / 2 == 1)

private def u (s : ℕ) := up (step s 1)
private def f (s : ℕ) := right (step s 3)
private def g (s : ℕ) := right (step s 2)
private abbrev EmptyAt (s : ℕ) := up s = false ∧ right s = false

/-- Center, east neighbor, north neighbor and flags for the two axes. -/
private structure Patch where
  c : ℕ
  e : ℕ
  n : ℕ
  l : Bool
  b : Bool
  deriving DecidableEq

private def patch (k : ℕ) : Patch where
  c := fieldAt centers 7 k
  e := fieldAt east 7 k
  n := fieldAt north 7 k
  l := fieldAt leftAxis 1 k == 1
  b := fieldAt bottomAxis 1 k == 1

private def Patch.sw (p : Patch) : Patch :=
  ⟨step p.c 0, step p.c 1, step p.c 2, p.l, p.b⟩

private def Patch.se (p : Patch) : Patch :=
  ⟨step p.c 1, step p.e 0, step p.c 3, false, p.b⟩

private def Patch.nw (p : Patch) : Patch :=
  ⟨step p.c 2, step p.c 3, step p.n 0, p.l, false⟩

private def Patch.ne (p : Patch) : Patch :=
  ⟨step p.c 3, step p.e 2, step p.n 1, false, false⟩

private structure Local (p : Patch) : Prop where
  ev : up (step p.c 0) = up p.c
  eh : right (step p.c 0) = right p.c
  vr : up (step p.c 2) = up p.c
  hr : right (step p.c 1) = right p.c
  ur : up (step p.c 3) = u p.c
  vb : p.b = true → u p.c = right p.c
  vs : u p.n = xor (u p.c) (right p.n)
  hl : p.l = true → g p.c = up p.c
  hs : g p.e = xor (f p.c) (up p.e)
  mid : f p.c = xor (g p.c) (u p.c)
  gap : EmptyAt p.e → EmptyAt p.n → EmptyAt (step p.c 3)

private abbrev test (k : ℕ) :=
  let p := patch k
  up (step p.c 0) = up p.c ∧ right (step p.c 0) = right p.c ∧
  up (step p.c 2) = up p.c ∧ right (step p.c 1) = right p.c ∧
  up (step p.c 3) = u p.c ∧
  (p.b = true → u p.c = right p.c) ∧ u p.n = xor (u p.c) (right p.n) ∧
  (p.l = true → g p.c = up p.c) ∧ g p.e = xor (f p.c) (up p.e) ∧
  f p.c = xor (g p.c) (u p.c) ∧
  (EmptyAt p.e → EmptyAt p.n → EmptyAt (step p.c 3)) ∧
  p.sw = patch (fieldAt link0 10 k % 517) ∧
  p.se = patch (fieldAt link1 10 k % 517) ∧
  p.nw = patch (fieldAt link2 10 k % 517) ∧
  p.ne = patch (fieldAt link3 10 k % 517)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ k : Fin 517, test k.val := by decide +kernel

private def Present (p : Patch) : Prop := ∃ i : Fin 517, p = patch i

private theorem expand {p : Patch} (h : Present p) :
    Local p ∧ Present p.sw ∧ Present p.se ∧ Present p.nw ∧ Present p.ne := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨a,b,c,d,e,l,m,n,o,r,t,h₀,h₁,h₂,h₃⟩ := checked k
  exact ⟨⟨a,b,c,d,e,l,m,n,o,r,t⟩,
    ⟨⟨_, Nat.mod_lt _ (by decide)⟩, h₀⟩, ⟨⟨_, Nat.mod_lt _ (by decide)⟩, h₁⟩,
    ⟨⟨_, Nat.mod_lt _ (by decide)⟩, h₂⟩, ⟨⟨_, Nat.mod_lt _ (by decide)⟩, h₃⟩⟩

private lemma binary (x : ℕ) : ∃ i, x = 2*i ∨ x = 2*i+1 :=
  ⟨x/2, by omega⟩

/-- An 81-state calculation from a pair of coordinates. -/
def state (x y : ℕ) : ℕ :=
  if x + y = 0 then 0 else step (state (x/2) (y/2)) (x%2 + 2*(y%2))
termination_by x + y
decreasing_by omega

private lemma s00 (x y : ℕ) : state (2*x) (2*y) = step (state x y) 0 := by
  rw [state]
  split
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    rw [state]
    decide
  · rw [show 2*x/2 = x by omega, show 2*y/2 = y by omega]
    congr 1
    omega

private lemma s10 (x y : ℕ) : state (2*x+1) (2*y) = step (state x y) 1 := by
  rw [state, if_neg (by omega), show (2*x+1)/2 = x by omega, show 2*y/2 = y by omega]
  congr 1
  omega

private lemma s01 (x y : ℕ) : state (2*x) (2*y+1) = step (state x y) 2 := by
  rw [state, if_neg (by omega), show 2*x/2 = x by omega, show (2*y+1)/2 = y by omega]
  congr 1
  omega

private lemma s11 (x y : ℕ) : state (2*x+1) (2*y+1) = step (state x y) 3 := by
  rw [state, if_neg (by omega), show (2*x+1)/2 = x by omega, show (2*y+1)/2 = y by omega]
  congr 1
  omega

private def near (x y : ℕ) : Patch :=
  ⟨state x y, state (x+1) y, state x (y+1), decide (x = 0), decide (y = 0)⟩

private theorem covered (x y : ℕ) : Present (near x y) := by
  by_cases h : x + y = 0
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    refine ⟨0, ?_⟩
    have o : state 0 0 = 0 := by rw [state]; rfl
    unfold near
    rw [show state (0+1) 0 = step (state 0 0) 1 from s10 0 0,
        show state 0 (0+1) = step (state 0 0) 2 from s01 0 0, o]
    decide
  obtain ⟨a, ha⟩ := binary x
  obtain ⟨b, hb⟩ := binary y
  have tiles := (expand (covered a b)).2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · convert tiles.1 using 1
    simp [near, Patch.sw, s00, s01, s10]
  · convert tiles.2.2.1 using 1
    simp [near, Patch.nw, show 2*b+1+1 = 2*(b+1) by omega, s00, s01, s11]
  · convert tiles.2.1 using 1
    simp [near, Patch.se, show 2*a+1+1 = 2*(a+1) by omega, s00, s10, s11]
  · convert tiles.2.2.2 using 1
    simp [near, Patch.ne, show 2*a+1+1 = 2*(a+1) by omega,
      show 2*b+1+1 = 2*(b+1) by omega, s01, s10, s11]
termination_by x + y
decreasing_by omega

private theorem rules (x y : ℕ) : Local (near x y) := (expand (covered x y)).1

/-- A model of all the weaving equations. -/
def machine : Lattice where
  v x y := up (state x y)
  h x y := right (state x y)
  v0 := by rw [show state 0 0 = 0 by rw [state]; rfl]; decide
  h0 := by rw [show state 0 0 = 0 by rw [state]; rfl]; decide
  ve x y := by rw [s00]; exact (rules x y).ev
  vr x y := by
    obtain ⟨a, rfl | rfl⟩ := binary x
    · rw [s01, s00]
      exact (rules a y).vr.trans (rules a y).ev.symm
    · rw [s11, s10]
      exact (rules a y).ur
  he x y := by rw [s00]; exact (rules x y).eh
  hr x y := by rw [s10]; exact (rules x y).hr
  vb x := by
    rw [show state (2*x+1) 0 = _ from s10 x 0]
    exact (rules x 0).vb rfl
  vs x y := by rw [s10, s10]; exact (rules x y).vs
  hl y := by
    rw [show state 0 (2*y+1) = _ from s01 0 y]
    exact (rules 0 y).hl rfl
  hs x y := by
    obtain ⟨a, rfl | rfl⟩ := binary x
    · rw [s11, s01]
      exact (rules a y).mid.trans (congrArg (xor (g (state a y))) (rules a y).ur.symm)
    · rw [show 2*a+1+1 = 2*(a+1) by omega, s01, s11]
      exact (rules a y).hs.trans (congrArg (xor (f (state a y))) (rules (a+1) y).vr.symm)

/-- Uniqueness on every point of the infinite quadrant. A new horizontal
edge may depend on the vertical edge at the same point, in that order. -/
theorem agree (p q : Lattice) (x y : ℕ) :
    p.v x y = q.v x y ∧ p.h x y = q.h x y := by
  induction t : x + y using Nat.strong_induction_on generalizing x y with
  | h t ih =>
    have prev (a b : ℕ) (lt : a+b < x+y) := ih (a+b) (by omega) a b rfl
    by_cases hz : x + y = 0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      exact ⟨p.v0.trans q.v0.symm, p.h0.trans q.h0.symm⟩
    have vert : p.v x y = q.v x y := by
      obtain ⟨b, rfl | rfl⟩ := binary y
      · obtain ⟨a, rfl | rfl⟩ := binary x
        · rw [p.ve, q.ve]
          exact (prev a b (by omega)).1
        · cases b with
          | zero =>
            rw [Nat.mul_zero, p.vb, q.vb]
            exact (prev a 0 (by omega)).2
          | succ b =>
            rw [p.vs, q.vs, (prev (2*a+1) (2*b) (by omega)).1, (prev a (b+1) (by omega)).2]
      · rw [p.vr, q.vr]
        exact (prev x (2*b) (by omega)).1
    refine ⟨vert, ?_⟩
    obtain ⟨b, rfl | rfl⟩ := binary y
    · obtain ⟨a, rfl | rfl⟩ := binary x
      · rw [p.he, q.he]
        exact (prev a b (by omega)).2
      · rw [p.hr, q.hr]
        exact (prev a b (by omega)).2
    · cases x with
      | zero =>
        rw [p.hl, q.hl]
        exact (prev 0 b (by omega)).1
      | succ a =>
        rw [p.hs, q.hs, vert, (prev a (2*b+1) (by omega)).2]

theorem automatic (p : Lattice) (x y : ℕ) :
    p.v x y = up (state x y) ∧ p.h x y = right (state x y) :=
  agree p machine x y

theorem midpoint (p : Lattice) (x y : ℕ)
    (he : p.blank (x+1) y) (hn : p.blank x (y+1)) :
    p.blank (2*x+1) (2*y+1) := by
  unfold Lattice.blank at *
  rw [(automatic p _ _).1, (automatic p _ _).2] at he hn ⊢
  rw [s11]
  exact (rules x y).gap he hn

theorem even_point (p : Lattice) (x y : ℕ) :
    p.blank (2*x) (2*y) ↔ p.blank x y := by
  simp only [Lattice.blank, p.ve, p.he]

/-- A consecutive horizontal-coordinate interval on the antidiagonal. -/
def Run (p : Lattice) (n a len : ℕ) : Prop :=
  a + len ≤ n + 1 ∧ ∀ i, a ≤ i → i < a + len → p.blank i (n - i)

theorem Run.lift {p : Lattice} {n a len : ℕ} (r : Run p n a len) (h : 0 < len) :
    Run p (2*n) (2*a) (2*len - 1) := by
  obtain ⟨h₁, hr⟩ := r
  refine ⟨by omega, ?_⟩
  intro i hi hj
  obtain ⟨x, rfl | rfl⟩ := binary i
  · rw [show 2*n-2*x = 2*(n-x) by omega, even_point]
    exact hr x (by omega) (by omega)
  · rw [show 2*n-(2*x+1) = 2*(n-(x+1))+1 by omega]
    apply midpoint
    · exact hr (x+1) (by omega) (by omega)
    · rw [show n-(x+1)+1 = n-x by omega]
      exact hr x (by omega) (by omega)

theorem Run.project {p : Lattice} {n a len : ℕ} (r : Run p (2*n) a len) :
    Run p n ((a+1)/2) (len/2) := by
  obtain ⟨h₁, hr⟩ := r
  refine ⟨by omega, ?_⟩
  intro i hi hj
  specialize hr (2*i) (by omega) (by omega)
  rwa [show 2*n-2*i = 2*(n-i) by omega, even_point] at hr

open Finset

open scoped Classical in
private noncomputable def lengths (p : Lattice) (n : ℕ) : Finset ℕ :=
  {l ∈ range (n+2) | ∃ a, Run p n a l}

private theorem has_length (p : Lattice) (n l : ℕ) :
    l ∈ lengths p n ↔ ∃ a, Run p n a l := by
  classical
  simp only [lengths, mem_filter, mem_range]
  exact and_iff_right_of_imp fun ⟨a, r⟩ => by have := r.1; omega

private theorem nonempty_lengths (p : Lattice) (n : ℕ) : (lengths p n).Nonempty :=
  ⟨0, (has_length p n 0).mpr ⟨0, by simp [Run]⟩⟩

/-- OEIS A337621, including length zero for a diagonal without blanks. -/
noncomputable def longest (p : Lattice) (n : ℕ) : ℕ :=
  (lengths p n).max' (nonempty_lengths p n)

theorem attained (p : Lattice) (n : ℕ) : ∃ a, Run p n a (longest p n) :=
  (has_length p n _).mp (max'_mem _ _)

theorem Run.le {p : Lattice} {n a len : ℕ} (r : Run p n a len) :
    len ≤ longest p n :=
  le_max' _ _ ((has_length p n _).mpr ⟨a, r⟩)

/-- Rémy Sigrist's conjectured absolute error bound. -/
theorem doubling (p : Lattice) (n : ℕ) :
    Nat.dist (longest p (2*n)) (2 * longest p n) ≤ 1 := by
  obtain ⟨a, ha⟩ := attained p n
  obtain ⟨b, hb⟩ := attained p (2*n)
  have upper := hb.project.le
  unfold Nat.dist
  by_cases h : 0 < longest p n
  · have lower := (ha.lift h).le
    omega
  · omega

end Conant
