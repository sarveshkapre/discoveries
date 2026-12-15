-- Nine-vertex specialization of the search credited in NineEngine.lean.
import NineEngine

namespace PEqualNP.Outside.NineVertex
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

lemma bound5 : Imp [] 5 11 :=
  okR_imp topC_ok (x := (5, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound3 : Imp [] 3 10 :=
  okR_imp topC_ok (x := (3, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound9 : Imp [] 9 9 :=
  okR_imp topC_ok (x := (9, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound33 : Imp [] 33 9 :=
  okR_imp topC_ok (x := (33, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound1 : Imp [] 1 12 :=
  okR_imp topC_ok (x := (1, 12)) (Q := [(5, 11), (3, 10), (9, 9), (33, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 bound5 (fc0 bound3 (fc0 bound9 (fc0 bound33 fn0))))

lemma bound34 : Imp [] 34 10 :=
  okR_imp topC_ok (x := (34, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound66 : Imp [] 66 10 :=
  okR_imp topC_ok (x := (66, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound130 : Imp [] 130 10 :=
  okR_imp topC_ok (x := (130, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound2 : Imp [] 2 12 :=
  okR_imp topC_ok (x := (2, 12)) (Q := [(3, 10), (34, 10), (66, 10), (130, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 bound3 (fc0 bound34 (fc0 bound66 (fc0 bound130 fn0))))

lemma bound4 : Imp [] 4 12 :=
  okR_imp topC_ok (x := (4, 12)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound136 : Imp [] 136 11 :=
  okR_imp topC_ok (x := (136, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound10 : Imp [] 10 9 :=
  okR_imp topC_ok (x := (10, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound12 : Imp [] 12 9 :=
  okR_imp topC_ok (x := (12, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound8 : Imp [] 8 12 :=
  okR_imp topC_ok (x := (8, 12)) (Q := [(136, 11), (9, 9), (10, 9), (12, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 bound136 (fc0 bound9 (fc0 bound10 (fc0 bound12 fn0))))

lemma bound36 : Imp [] 36 10 :=
  okR_imp topC_ok (x := (36, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound288 : Imp [] 288 10 :=
  okR_imp topC_ok (x := (288, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound32 : Imp [] 32 12 :=
  okR_imp topC_ok (x := (32, 12)) (Q := [(34, 10), (36, 10), (288, 10), (33, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 bound34 (fc0 bound36 (fc0 bound288 (fc0 bound33 fn0))))

lemma bound132 : Imp [] 132 10 :=
  okR_imp topC_ok (x := (132, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound129 : Imp [] 129 9 :=
  okR_imp topC_ok (x := (129, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound128 : Imp [] 128 12 :=
  okR_imp topC_ok (x := (128, 12)) (Q := [(136, 11), (130, 10), (132, 10), (129, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 bound136 (fc0 bound130 (fc0 bound132 (fc0 bound129 fn0))))

lemma bound64 : Imp [] 64 11 :=
  okR_imp topC_ok (x := (64, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound256 : Imp [] 256 11 :=
  okR_imp topC_ok (x := (256, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound1024 : Imp [] 1024 11 :=
  okR_imp topC_ok (x := (1024, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound512 : Imp [] 512 10 :=
  okR_imp topC_ok (x := (512, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound2048 : Imp [] 2048 10 :=
  okR_imp topC_ok (x := (2048, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma bound8192 : Imp [] 8192 10 :=
  okR_imp topC_ok (x := (8192, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0

lemma allSubs : ∀ e ∈ [(1, 12), (2, 12), (4, 12), (8, 12), (32, 12), (128, 12), (64, 11), (256, 11), (1024, 11), (512, 10), (2048, 10), (8192, 10)] , Imp [] e.1 e.2 :=
  (fc0 bound1 (fc0 bound2 (fc0 bound4 (fc0 bound8 (fc0 bound32 (fc0 bound128 (fc0 bound64 (fc0 bound256 (fc0 bound1024 (fc0 bound512 (fc0 bound2048 (fc0 bound8192 fn0))))))))))))

#print axioms allSubs

end PEqualNP.Outside.NineVertex
