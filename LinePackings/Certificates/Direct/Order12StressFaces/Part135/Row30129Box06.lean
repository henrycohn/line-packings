module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.box30129_6_gram122

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_6_gram4 : Tree 12 := .split 0 0x0 4 5 (69984104083915) box30129_6_gram5 box30129_6_gram18
private theorem box30129_6_gram4_checked : box30129_6_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram4_run box30129_6_gram4_left_eq box30129_6_gram4_right_eq box30129_6_gram5_checked box30129_6_gram18_checked

def box30129_6_gram3 : Tree 12 := .split 0 0x0 5 8 (-82294194938272) box30129_6_gram4 box30129_6_gram37
private theorem box30129_6_gram3_checked : box30129_6_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram3_run box30129_6_gram3_left_eq box30129_6_gram3_right_eq box30129_6_gram4_checked box30129_6_gram37_checked

def box30129_6_gram2 : Tree 12 := .split 1 0x4295 2 8 (-131876873571903) box30129_6_gram3 box30129_6_gram44
private theorem box30129_6_gram2_checked : box30129_6_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram2_run box30129_6_gram2_left_eq box30129_6_gram2_right_eq box30129_6_gram3_checked box30129_6_gram44_checked

def box30129_6_gram1 : Tree 12 := .split 0 0x0 4 5 (115447380884958) box30129_6_gram2 box30129_6_gram67
private theorem box30129_6_gram1_checked : box30129_6_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_6_gram1_run box30129_6_gram1_left_eq box30129_6_gram1_right_eq box30129_6_gram2_checked box30129_6_gram67_checked

def box30129_6_gram0 : Tree 12 := .split 3 0x85ba82b565b2 2 8 (-57379812656762) box30129_6_gram1 box30129_6_gram122
private theorem box30129_6_gram0_checked : box30129_6_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_start = true :=
  Tree.checkToFrom_split_eq box30129_6_gram0_run box30129_6_gram0_left_eq box30129_6_gram0_right_eq box30129_6_gram1_checked box30129_6_gram122_checked

def box30129_6 : CoherenceTree 12 := .box box30129_6_gram0

theorem box30129_6_checked : box30129_6.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30129_6_gram0)
    box30129_6_start_eq box30129_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
