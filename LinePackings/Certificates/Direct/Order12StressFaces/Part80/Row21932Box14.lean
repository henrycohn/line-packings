module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.box21932_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.box21932_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.box21932_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.box21932_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.box21932_14_gram66

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_14_gram16 : Tree 12 := .split 7 0x4372703232102153532132102153 2 4 (-86776338464736) box21932_14_gram17 box21932_14_gram34
private theorem box21932_14_gram16_checked : box21932_14_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram16_run box21932_14_gram16_left_eq box21932_14_gram16_right_eq box21932_14_gram17_checked box21932_14_gram34_checked

def box21932_14_gram15 : Tree 12 := .split 0 0x0 1 2 (87770709322683) box21932_14_gram16 box21932_14_gram49
private theorem box21932_14_gram15_checked : box21932_14_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram15_run box21932_14_gram15_left_eq box21932_14_gram15_right_eq box21932_14_gram16_checked box21932_14_gram49_checked

def box21932_14_gram14 : Tree 12 := .split 0 0x0 2 4 (-67443679729394) box21932_14_gram15 box21932_14_gram66
private theorem box21932_14_gram14_checked : box21932_14_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram14_run box21932_14_gram14_left_eq box21932_14_gram14_right_eq box21932_14_gram15_checked box21932_14_gram66_checked

def box21932_14_gram0 : Tree 12 := .split 1 0x8531 2 4 (-106108997200078) box21932_14_gram1 box21932_14_gram14
private theorem box21932_14_gram0_checked : box21932_14_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_start = true :=
  Tree.checkToFrom_split_eq box21932_14_gram0_run box21932_14_gram0_left_eq box21932_14_gram0_right_eq box21932_14_gram1_checked box21932_14_gram14_checked

def box21932_14 : CoherenceTree 12 := .box box21932_14_gram0

theorem box21932_14_checked : box21932_14.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21932_14_gram0)
    box21932_14_start_eq box21932_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
