module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.box21980_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.box21980_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.box21980_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.box21980_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.box21980_11_gram48

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21980_11_gram6 : Tree 12 := .split 0 0x0 1 6 (-111267909679485) box21980_11_gram7 box21980_11_gram18
private theorem box21980_11_gram6_checked : box21980_11_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram6_run box21980_11_gram6_left_eq box21980_11_gram6_right_eq box21980_11_gram7_checked box21980_11_gram18_checked

def box21980_11_gram2 : Tree 12 := .split 15 0x5021321021537032543153213210215353212153532143212153a1423251 1 6 (-127765819163640) box21980_11_gram3 box21980_11_gram6
private theorem box21980_11_gram2_checked : box21980_11_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram2_run box21980_11_gram2_left_eq box21980_11_gram2_right_eq box21980_11_gram3_checked box21980_11_gram6_checked

def box21980_11_gram1 : Tree 12 := .split 1 0x2130 1 2 (87413832816476) box21980_11_gram2 box21980_11_gram25
private theorem box21980_11_gram1_checked : box21980_11_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram1_run box21980_11_gram1_left_eq box21980_11_gram1_right_eq box21980_11_gram2_checked box21980_11_gram25_checked

def box21980_11_gram0 : Tree 12 := .split 2 0x61856581 1 6 (-94770000195330) box21980_11_gram1 box21980_11_gram48
private theorem box21980_11_gram0_checked : box21980_11_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_start = true :=
  Tree.checkToFrom_split_eq box21980_11_gram0_run box21980_11_gram0_left_eq box21980_11_gram0_right_eq box21980_11_gram1_checked box21980_11_gram48_checked

def box21980_11 : CoherenceTree 12 := .box box21980_11_gram0

theorem box21980_11_checked : box21980_11.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21980_11_gram0)
    box21980_11_start_eq box21980_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
