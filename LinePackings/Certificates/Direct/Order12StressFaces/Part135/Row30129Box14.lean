module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.box30129_14_gram178

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_14_gram42 : Tree 12 := .split 0 0x0 5 8 (-112293668944570) box30129_14_gram43 box30129_14_gram44
private theorem box30129_14_gram42_checked : box30129_14_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram42_run box30129_14_gram42_left_eq box30129_14_gram42_right_eq box30129_14_gram43_checked box30129_14_gram44_checked

def box30129_14_gram24 : Tree 12 := .split 3 0xb194b4859154 2 8 (-175278183727877) box30129_14_gram25 box30129_14_gram42
private theorem box30129_14_gram24_checked : box30129_14_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram24_run box30129_14_gram24_left_eq box30129_14_gram24_right_eq box30129_14_gram25_checked box30129_14_gram42_checked

def box30129_14_gram4 : Tree 12 := .split 1 0x86b5 4 5 (74983650737726) box30129_14_gram5 box30129_14_gram24
private theorem box30129_14_gram4_checked : box30129_14_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram4_run box30129_14_gram4_left_eq box30129_14_gram4_right_eq box30129_14_gram5_checked box30129_14_gram24_checked

def box30129_14_gram3 : Tree 12 := .split 0 0x0 5 8 (-87143645002853) box30129_14_gram4 box30129_14_gram63
private theorem box30129_14_gram3_checked : box30129_14_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram3_run box30129_14_gram3_left_eq box30129_14_gram3_right_eq box30129_14_gram4_checked box30129_14_gram63_checked

def box30129_14_gram86 : Tree 12 := .split 0 0x0 5 8 (-87143645002853) box30129_14_gram87 box30129_14_gram106
private theorem box30129_14_gram86_checked : box30129_14_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram86_run box30129_14_gram86_left_eq box30129_14_gram86_right_eq box30129_14_gram87_checked box30129_14_gram106_checked

def box30129_14_gram2 : Tree 12 := .split 1 0x4295 2 8 (-141226945713247) box30129_14_gram3 box30129_14_gram86
private theorem box30129_14_gram2_checked : box30129_14_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram2_run box30129_14_gram2_left_eq box30129_14_gram2_right_eq box30129_14_gram3_checked box30129_14_gram86_checked

def box30129_14_gram1 : Tree 12 := .split 0 0x0 4 5 (117249782644779) box30129_14_gram2 box30129_14_gram123
private theorem box30129_14_gram1_checked : box30129_14_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram1_run box30129_14_gram1_left_eq box30129_14_gram1_right_eq box30129_14_gram2_checked box30129_14_gram123_checked

def box30129_14_gram0 : Tree 12 := .split 4 0x85ba82b565b254a1 2 8 (-73124469683987) box30129_14_gram1 box30129_14_gram178
private theorem box30129_14_gram0_checked : box30129_14_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_start = true :=
  Tree.checkToFrom_split_eq box30129_14_gram0_run box30129_14_gram0_left_eq box30129_14_gram0_right_eq box30129_14_gram1_checked box30129_14_gram178_checked

def box30129_14 : CoherenceTree 12 := .box box30129_14_gram0

theorem box30129_14_checked : box30129_14.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30129_14_gram0)
    box30129_14_start_eq box30129_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
