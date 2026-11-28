module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.box21891_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.box21891_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.box21891_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.box21891_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14.box21891_14_gram46

/-! # Gram checks for row 21891 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_14_gram10 : Tree 12 := .split 5 0x70322153a34143723251 2 4 (-86776338464736) box21891_14_gram11 box21891_14_gram24
private theorem box21891_14_gram10_checked : box21891_14_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram10_run box21891_14_gram10_left_eq box21891_14_gram10_right_eq box21891_14_gram11_checked box21891_14_gram24_checked

def box21891_14_gram9 : Tree 12 := .split 0 0x0 1 2 (87770709322683) box21891_14_gram10 box21891_14_gram33
private theorem box21891_14_gram9_checked : box21891_14_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box21891_14_gram9_run box21891_14_gram9_left_eq box21891_14_gram9_right_eq box21891_14_gram10_checked box21891_14_gram33_checked

def box21891_14_gram8 : Tree 12 := .split 0 0x0 2 4 (-67443679729394) box21891_14_gram9 box21891_14_gram46
private theorem box21891_14_gram8_checked : box21891_14_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_14_gram8_run box21891_14_gram8_left_eq box21891_14_gram8_right_eq box21891_14_gram9_checked box21891_14_gram46_checked

def box21891_14_gram0 : Tree 12 := .split 8 0x50212130321021535371437185312130 2 4 (-106108997200078) box21891_14_gram1 box21891_14_gram8
private theorem box21891_14_gram0_checked : box21891_14_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_14_start = true :=
  Tree.checkToFrom_split_eq box21891_14_gram0_run box21891_14_gram0_left_eq box21891_14_gram0_right_eq box21891_14_gram1_checked box21891_14_gram8_checked

def box21891_14 : CoherenceTree 12 := .box box21891_14_gram0

theorem box21891_14_checked : box21891_14.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21891_14_gram0)
    box21891_14_start_eq box21891_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
