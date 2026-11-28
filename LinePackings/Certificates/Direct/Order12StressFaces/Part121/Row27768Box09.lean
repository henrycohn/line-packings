module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.box27768_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.box27768_9_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.box27768_9_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.box27768_9_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.box27768_9_gram48

/-! # Gram checks for row 27768 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_9_gram6 : Tree 12 := .split 0 0x0 1 2 (55825171224638) box27768_9_gram7 box27768_9_gram16
private theorem box27768_9_gram6_checked : box27768_9_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram6_run box27768_9_gram6_left_eq box27768_9_gram6_right_eq box27768_9_gram7_checked box27768_9_gram16_checked

def box27768_9_gram2 : Tree 12 := .split 0 0x0 0 5 (72551732516032) box27768_9_gram3 box27768_9_gram6
private theorem box27768_9_gram2_checked : box27768_9_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram2_run box27768_9_gram2_left_eq box27768_9_gram2_right_eq box27768_9_gram3_checked box27768_9_gram6_checked

def box27768_9_gram1 : Tree 12 := .split 0 0x0 1 2 (88332935587362) box27768_9_gram2 box27768_9_gram35
private theorem box27768_9_gram1_checked : box27768_9_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram1_run box27768_9_gram1_left_eq box27768_9_gram1_right_eq box27768_9_gram2_checked box27768_9_gram35_checked

def box27768_9_gram0 : Tree 12 := .split 6 0x2130321087a175a192402130 0 5 (117528569079968) box27768_9_gram1 box27768_9_gram48
private theorem box27768_9_gram0_checked : box27768_9_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_start = true :=
  Tree.checkToFrom_split_eq box27768_9_gram0_run box27768_9_gram0_left_eq box27768_9_gram0_right_eq box27768_9_gram1_checked box27768_9_gram48_checked

def box27768_9 : CoherenceTree 12 := .box box27768_9_gram0

theorem box27768_9_checked : box27768_9.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27768_9_gram0)
    box27768_9_start_eq box27768_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
