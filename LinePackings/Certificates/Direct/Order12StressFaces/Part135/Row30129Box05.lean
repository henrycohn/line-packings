module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.box30129_5_gram122

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_5_gram4 : Tree 12 := .split 0 0x0 4 5 (69132184190016) box30129_5_gram5 box30129_5_gram18
private theorem box30129_5_gram4_checked : box30129_5_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram4_run box30129_5_gram4_left_eq box30129_5_gram4_right_eq box30129_5_gram5_checked box30129_5_gram18_checked

def box30129_5_gram3 : Tree 12 := .split 0 0x0 5 8 (-81660115695471) box30129_5_gram4 box30129_5_gram41
private theorem box30129_5_gram3_checked : box30129_5_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram3_run box30129_5_gram3_left_eq box30129_5_gram3_right_eq box30129_5_gram4_checked box30129_5_gram41_checked

def box30129_5_gram2 : Tree 12 := .split 1 0x4295 2 8 (-130775167587075) box30129_5_gram3 box30129_5_gram46
private theorem box30129_5_gram2_checked : box30129_5_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram2_run box30129_5_gram2_left_eq box30129_5_gram2_right_eq box30129_5_gram3_checked box30129_5_gram46_checked

def box30129_5_gram1 : Tree 12 := .split 0 0x0 4 5 (114756288986714) box30129_5_gram2 box30129_5_gram69
private theorem box30129_5_gram1_checked : box30129_5_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_5_gram1_run box30129_5_gram1_left_eq box30129_5_gram1_right_eq box30129_5_gram2_checked box30129_5_gram69_checked

def box30129_5_gram0 : Tree 12 := .split 3 0x85ba82b565b2 2 8 (-55545836594040) box30129_5_gram1 box30129_5_gram122
private theorem box30129_5_gram0_checked : box30129_5_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_start = true :=
  Tree.checkToFrom_split_eq box30129_5_gram0_run box30129_5_gram0_left_eq box30129_5_gram0_right_eq box30129_5_gram1_checked box30129_5_gram122_checked

def box30129_5 : CoherenceTree 12 := .box box30129_5_gram0

theorem box30129_5_checked : box30129_5.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30129_5_gram0)
    box30129_5_start_eq box30129_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
