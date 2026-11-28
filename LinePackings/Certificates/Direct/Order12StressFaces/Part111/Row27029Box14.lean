module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.box27029_14_gram74

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_14_gram49 : Tree 12 := .split 0 0x0 1 11 (107768652374049) box27029_14_gram50 box27029_14_gram59
private theorem box27029_14_gram49_checked : box27029_14_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram49_run box27029_14_gram49_left_eq box27029_14_gram49_right_eq box27029_14_gram50_checked box27029_14_gram59_checked

def box27029_14_gram23 : Tree 12 := .split 0 0x0 3 11 (-62301049663311) box27029_14_gram24 box27029_14_gram49
private theorem box27029_14_gram23_checked : box27029_14_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram23_run box27029_14_gram23_left_eq box27029_14_gram23_right_eq box27029_14_gram24_checked box27029_14_gram49_checked

def box27029_14_gram15 : Tree 12 := .split 0 0x0 1 11 (87456498500358) box27029_14_gram16 box27029_14_gram23
private theorem box27029_14_gram15_checked : box27029_14_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram15_run box27029_14_gram15_left_eq box27029_14_gram15_right_eq box27029_14_gram16_checked box27029_14_gram23_checked

def box27029_14_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-95823737067912) box27029_14_gram2 box27029_14_gram15
private theorem box27029_14_gram1_checked : box27029_14_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram1_run box27029_14_gram1_left_eq box27029_14_gram1_right_eq box27029_14_gram2_checked box27029_14_gram15_checked

def box27029_14_gram0 : Tree 12 := .split 10 0x54103210502121505021a3b5b352b152b0528271 1 11 (128080806247741) box27029_14_gram1 box27029_14_gram74
private theorem box27029_14_gram0_checked : box27029_14_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_start = true :=
  Tree.checkToFrom_split_eq box27029_14_gram0_run box27029_14_gram0_left_eq box27029_14_gram0_right_eq box27029_14_gram1_checked box27029_14_gram74_checked

def box27029_14 : CoherenceTree 12 := .box box27029_14_gram0

theorem box27029_14_checked : box27029_14.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27029_14_gram0)
    box27029_14_start_eq box27029_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
