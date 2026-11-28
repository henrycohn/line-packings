module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.box21109_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.box21109_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07.box21109_7_gram18

/-! # Gram checks for row 21109 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_7_gram2 : Tree 12 := .split 0 0x0 1 2 (84284520515654) box21109_7_gram3 box21109_7_gram18
private theorem box21109_7_gram2_checked : box21109_7_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_7_gram2_run box21109_7_gram2_left_eq box21109_7_gram2_right_eq box21109_7_gram3_checked box21109_7_gram18_checked

def box21109_7_gram0 : Tree 12 := .split 30 0x705454815021213032108453548121308453215354103210215354325021213032102153213032107485738584752153904332606340213063103210 0 7 (143168768554153) box21109_7_gram1 box21109_7_gram2
private theorem box21109_7_gram0_checked : box21109_7_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_7_start = true :=
  Tree.checkToFrom_split_eq box21109_7_gram0_run box21109_7_gram0_left_eq box21109_7_gram0_right_eq box21109_7_gram1_checked box21109_7_gram2_checked

def box21109_7 : CoherenceTree 12 := .box box21109_7_gram0

theorem box21109_7_checked : box21109_7.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21109_7_gram0)
    box21109_7_start_eq box21109_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
