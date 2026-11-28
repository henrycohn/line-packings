module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.box17457_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.box17457_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.box17457_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.box17457_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.box17457_15_gram18

/-! # Gram checks for row 17457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17457_15_gram4 : Tree 12 := .split 5 0xba42b98598534253b543 0 5 (72146652129159) box17457_15_gram5 box17457_15_gram6
private theorem box17457_15_gram4_checked : box17457_15_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_15_gram4_run box17457_15_gram4_left_eq box17457_15_gram4_right_eq box17457_15_gram5_checked box17457_15_gram6_checked

def box17457_15_gram3 : Tree 12 := .split 0 0x0 3 5 (-70065270239198) box17457_15_gram4 box17457_15_gram17
private theorem box17457_15_gram3_checked : box17457_15_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_15_gram3_run box17457_15_gram3_left_eq box17457_15_gram3_right_eq box17457_15_gram4_checked box17457_15_gram17_checked

def box17457_15_gram2 : Tree 12 := .split 0 0x0 0 5 (110539420681427) box17457_15_gram3 box17457_15_gram18
private theorem box17457_15_gram2_checked : box17457_15_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_15_gram2_run box17457_15_gram2_left_eq box17457_15_gram2_right_eq box17457_15_gram3_checked box17457_15_gram18_checked

def box17457_15_gram0 : Tree 12 := .split 6 0x32808032328042756394b382 3 5 (-110254168524794) box17457_15_gram1 box17457_15_gram2
private theorem box17457_15_gram0_checked : box17457_15_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_start = true :=
  Tree.checkToFrom_split_eq box17457_15_gram0_run box17457_15_gram0_left_eq box17457_15_gram0_right_eq box17457_15_gram1_checked box17457_15_gram2_checked

def box17457_15 : CoherenceTree 12 := .box box17457_15_gram0

theorem box17457_15_checked : box17457_15.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17457_15_gram0)
    box17457_15_start_eq box17457_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
