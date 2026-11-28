module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Certificates.Direct.FaceGroupIndices
public import LinePackings.Certificates.Direct.Order12Faces.Part00
public import LinePackings.Certificates.Direct.Order12Faces.Part01
public import LinePackings.Certificates.Direct.Order12Faces.Part02
public import LinePackings.Certificates.Direct.Order12Faces.Part03
public import LinePackings.Certificates.Direct.Order12Faces.Part04
public import LinePackings.Certificates.Direct.Order12Faces.Part05
public import LinePackings.Certificates.Direct.Order12Faces.Part06
public import LinePackings.Certificates.Direct.Order12Faces.Part07
public import LinePackings.Certificates.Direct.Order12Faces.Part08
public import LinePackings.Certificates.Direct.Order12Faces.Part09
public import LinePackings.Certificates.Direct.Order12Faces.Part10
public import LinePackings.Certificates.Direct.Order12Faces.Part11
public import LinePackings.Certificates.Direct.Order12Faces.Part12
public import LinePackings.Certificates.Direct.Order12Faces.Part13
public import LinePackings.Certificates.Direct.Order12Faces.Part14
public import LinePackings.Certificates.Direct.Order12Faces.Part15
public import LinePackings.Certificates.Direct.Order12Faces.Part16
public import LinePackings.Certificates.Direct.Order12Faces.Part17
public import LinePackings.Certificates.Direct.Order12Faces.Part18
public import LinePackings.Certificates.Direct.Order12Faces.Part19
public import LinePackings.Certificates.Direct.Order12Faces.Part20
public import LinePackings.Certificates.Direct.Order12Faces.Part21
public import LinePackings.Certificates.Direct.Order12Faces.Part22
public import LinePackings.Certificates.Direct.Order12Faces.Part23
public import LinePackings.Certificates.Direct.Order12Faces.Part24
public import LinePackings.Certificates.Direct.Order12Faces.Part25

/-! # Lookup of the 311 remaining 12-line angle cases

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def groups : Array (List (FaceCase 12 Order12.bounds tab12)) := #[
  [], [], [case315], [], [],
  [], [case830], [], [case1028, case1030, case1031, case1105, case1106, case1134], [case1178, case1180],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [case4781], [case4955, case4956], [],
  [], [case5290], [], [], [],
  [case5831, case5832], [], [], [case6187, case6188, case6191], [case6358, case6360, case6361, case6362, case6363, case6365],
  [case6404, case6407, case6408, case6496, case6497, case6499, case6503, case6504, case6507, case6510, case6511, case6513, case6514, case6515], [case6539, case6540, case6542, case6641, case6642, case6646, case6647, case6648], [], [case6846, case6847, case6848, case6906], [case6971, case6972],
  [], [], [], [case7532, case7534, case7551], [case7564, case7580, case7584, case7585, case7597, case7605, case7610],
  [case7765, case7767, case7768, case7774, case7775, case7777, case7779], [case7860], [case7962, case7963], [], [],
  [], [], [case8672], [], [],
  [], [], [], [], [],
  [], [], [case9923], [], [case10157],
  [], [case10406], [case10592, case10602, case10603, case10604, case10611], [], [case10768, case10771, case10772, case10773, case10820, case10821, case10822, case10823],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [case12324], [], [], [],
  [], [], [], [], [],
  [], [case13636], [case13707], [], [case13955, case13982, case13984, case13986, case13988],
  [case14161, case14162, case14163], [], [], [], [],
  [case14752, case14753, case14754, case14755, case14756], [], [], [], [case15331, case15333, case15345],
  [case15383, case15393], [], [case15665, case15671, case15676, case15714, case15715], [case15795, case15796, case15797], [],
  [case16031, case16040, case16046, case16100, case16101, case16102, case16103], [case16163, case16166, case16167, case16169], [], [case16412, case16421, case16424, case16427, case16428, case16430, case16431, case16452], [case16534],
  [], [], [case16926], [], [case17221],
  [], [], [], [case17680, case17701], [case17879, case17886],
  [case17924, case17925, case17926], [], [], [], [case18517, case18518, case18519],
  [], [], [case18891], [case19032], [],
  [], [], [], [], [case19744, case19832, case19837, case19838],
  [], [case19980], [case20099, case20100], [case20263], [case20470, case20471, case20472],
  [case20601, case20602], [case20680, case20686, case20687, case20688], [], [case20937], [],
  [], [case21290], [case21408, case21409, case21410, case21424, case21425, case21427, case21428, case21429, case21430, case21431, case21445, case21452, case21453, case21460, case21461, case21462, case21463, case21466, case21467, case21475, case21476, case21481, case21482, case21483], [case21533, case21567], [case21687, case21688, case21697],
  [case21825], [case21967, case21970, case21971, case21972, case21974, case21975], [case22021, case22024, case22025, case22028, case22030], [], [case22364, case22365],
  [], [], [], [], [case22939, case22940, case22946],
  [case23125, case23167], [], [case23388], [case23448], [],
  [case23690, case23693, case23800, case23804, case23805, case23806], [case23888, case23905, case23906, case23907, case23908, case23909], [case23938, case24035], [case24164, case24165, case24166], [],
  [case24342, case24343], [], [], [case24746, case24817, case24818, case24826], [case24838, case24857, case24858, case24863, case24864, case24865, case24866, case24900],
  [], [], [case25225, case25231, case25232, case25234, case25235, case25337], [case25448], [],
  [case25601, case25604], [case25769, case25770, case25771, case25777, case25778, case25785, case25787, case25788, case25807, case25824, case25825, case25829, case25830, case25838, case25840], [case25886, case25888, case25889], [], [],
  [], [case26457, case26490], [case26576], [], [case26776, case26859],
  [case26903, case26964], [case27008, case27009], [], [], [],
  [], [], [case27855, case27890], [], [case28062],
  [], [case28363], [], [case28581, case28669], [case28748],
  [case28910], [], [case29119], [case29195, case29242, case29251, case29252, case29274, case29275], [],
  [case29535], [case29574], [], [case29852, case29853, case29937], [],
  [], [], [], [], [case30639],
  [case30756], []]

def find? := findFaceCase? groups ntab12
def indices := faceGroupIndices groups ntab12

theorem index_of_find? {i : ℕ} {c : FaceCase 12 Order12.bounds tab12}
    (h : find? i = some c) : c.index = i := index_of_findFaceCase? h

theorem mem_indices_iff {i : ℕ} : i ∈ indices ↔ ∃ c, find? i = some c :=
  mem_faceGroupIndices_iff

theorem coverage_count : indices.length = 311 := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
