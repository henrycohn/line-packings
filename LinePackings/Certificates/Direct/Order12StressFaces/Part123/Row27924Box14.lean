module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.box27924_14_gram72

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_14_gram17 : Tree 12 := .split 0 0x0 1 7 (-91727322030144) box27924_14_gram18 box27924_14_gram33
private theorem box27924_14_gram17_checked : box27924_14_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram17_run box27924_14_gram17_left_eq box27924_14_gram17_right_eq box27924_14_gram18_checked box27924_14_gram33_checked

def box27924_14_gram48 : Tree 12 := .split 3 0x928797833271 1 7 (-91727322030144) box27924_14_gram49 box27924_14_gram56
private theorem box27924_14_gram48_checked : box27924_14_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram48_run box27924_14_gram48_left_eq box27924_14_gram48_right_eq box27924_14_gram49_checked box27924_14_gram56_checked

def box27924_14_gram16 : Tree 12 := .split 1 0x8271 3 7 (65528254393507) box27924_14_gram17 box27924_14_gram48
private theorem box27924_14_gram16_checked : box27924_14_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram16_run box27924_14_gram16_left_eq box27924_14_gram16_right_eq box27924_14_gram17_checked box27924_14_gram48_checked

def box27924_14_gram15 : Tree 12 := .split 0 0x0 1 7 (-70744335439666) box27924_14_gram16 box27924_14_gram71
private theorem box27924_14_gram15_checked : box27924_14_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram15_run box27924_14_gram15_left_eq box27924_14_gram15_right_eq box27924_14_gram16_checked box27924_14_gram71_checked

def box27924_14_gram14 : Tree 12 := .split 0 0x0 3 7 (102278146528305) box27924_14_gram15 box27924_14_gram72
private theorem box27924_14_gram14_checked : box27924_14_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram14_run box27924_14_gram14_left_eq box27924_14_gram14_right_eq box27924_14_gram15_checked box27924_14_gram72_checked

def box27924_14_gram0 : Tree 12 := .split 3 0x7398a184b093 1 7 (-112710308620621) box27924_14_gram1 box27924_14_gram14
private theorem box27924_14_gram0_checked : box27924_14_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_start = true :=
  Tree.checkToFrom_split_eq box27924_14_gram0_run box27924_14_gram0_left_eq box27924_14_gram0_right_eq box27924_14_gram1_checked box27924_14_gram14_checked

def box27924_14 : CoherenceTree 12 := .box box27924_14_gram0

theorem box27924_14_checked : box27924_14.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27924_14_gram0)
    box27924_14_start_eq box27924_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
