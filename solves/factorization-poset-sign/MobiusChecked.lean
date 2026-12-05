import MobiusChecks0
import MobiusChecks1
import MobiusChecks2
import MobiusChecks3
import MobiusChecks4
import MobiusChecks5
import MobiusChecks6
import MobiusChecks7
import MobiusChecks8
import MobiusChecks9
import MobiusChecks10
import MobiusChecks11
import MobiusChecks12

namespace FactorPoset

private theorem checkedChunks (q : Fin 73) : ∀ r : Fin 24, GoodIndex (24*q.val+r.val) := by
  fin_cases q
  · exact verifiedChunk0
  · exact verifiedChunk1
  · exact verifiedChunk2
  · exact verifiedChunk3
  · exact verifiedChunk4
  · exact verifiedChunk5
  · exact verifiedChunk6
  · exact verifiedChunk7
  · exact verifiedChunk8
  · exact verifiedChunk9
  · exact verifiedChunk10
  · exact verifiedChunk11
  · exact verifiedChunk12
  · exact verifiedChunk13
  · exact verifiedChunk14
  · exact verifiedChunk15
  · exact verifiedChunk16
  · exact verifiedChunk17
  · exact verifiedChunk18
  · exact verifiedChunk19
  · exact verifiedChunk20
  · exact verifiedChunk21
  · exact verifiedChunk22
  · exact verifiedChunk23
  · exact verifiedChunk24
  · exact verifiedChunk25
  · exact verifiedChunk26
  · exact verifiedChunk27
  · exact verifiedChunk28
  · exact verifiedChunk29
  · exact verifiedChunk30
  · exact verifiedChunk31
  · exact verifiedChunk32
  · exact verifiedChunk33
  · exact verifiedChunk34
  · exact verifiedChunk35
  · exact verifiedChunk36
  · exact verifiedChunk37
  · exact verifiedChunk38
  · exact verifiedChunk39
  · exact verifiedChunk40
  · exact verifiedChunk41
  · exact verifiedChunk42
  · exact verifiedChunk43
  · exact verifiedChunk44
  · exact verifiedChunk45
  · exact verifiedChunk46
  · exact verifiedChunk47
  · exact verifiedChunk48
  · exact verifiedChunk49
  · exact verifiedChunk50
  · exact verifiedChunk51
  · exact verifiedChunk52
  · exact verifiedChunk53
  · exact verifiedChunk54
  · exact verifiedChunk55
  · exact verifiedChunk56
  · exact verifiedChunk57
  · exact verifiedChunk58
  · exact verifiedChunk59
  · exact verifiedChunk60
  · exact verifiedChunk61
  · exact verifiedChunk62
  · exact verifiedChunk63
  · exact verifiedChunk64
  · exact verifiedChunk65
  · exact verifiedChunk66
  · exact verifiedChunk67
  · exact verifiedChunk68
  · exact verifiedChunk69
  · exact verifiedChunk70
  · exact verifiedChunk71
  · exact verifiedChunk72

theorem checkedIndex (i : ℕ) (h : i < certificateSize) : GoodIndex i := by
  have hi : i < 1752 := h
  let q : Fin 73 := ⟨i/24,by omega⟩
  let r : Fin 24 := ⟨i%24,by omega⟩
  have hv := checkedChunks q r
  have he : 24*q.val+r.val=i := by dsimp [q,r]; omega
  exact he ▸ hv

end FactorPoset
