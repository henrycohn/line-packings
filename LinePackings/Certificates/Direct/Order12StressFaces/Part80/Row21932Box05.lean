module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.box21932_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.box21932_5_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.box21932_5_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.box21932_5_gram48

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_5_gram15 : Tree 12 := .split 0 0x0 1 2 (80448472648799) box21932_5_gram16 box21932_5_gram33
private theorem box21932_5_gram15_checked : box21932_5_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram15_run box21932_5_gram15_left_eq box21932_5_gram15_right_eq box21932_5_gram16_checked box21932_5_gram33_checked

def box21932_5_gram14 : Tree 12 := .split 0 0x0 2 4 (-62507358118652) box21932_5_gram15 box21932_5_gram48
private theorem box21932_5_gram14_checked : box21932_5_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram14_run box21932_5_gram14_left_eq box21932_5_gram14_right_eq box21932_5_gram15_checked box21932_5_gram48_checked

def box21932_5_gram0 : Tree 12 := .split 9 0x213032102153537173513251853194602130 2 4 (-106031161999617) box21932_5_gram1 box21932_5_gram14
private theorem box21932_5_gram0_checked : box21932_5_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_start = true :=
  Tree.checkToFrom_split_eq box21932_5_gram0_run box21932_5_gram0_left_eq box21932_5_gram0_right_eq box21932_5_gram1_checked box21932_5_gram14_checked

def box21932_5 : CoherenceTree 12 := .box box21932_5_gram0

theorem box21932_5_checked : box21932_5.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21932_5_gram0)
    box21932_5_start_eq box21932_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
