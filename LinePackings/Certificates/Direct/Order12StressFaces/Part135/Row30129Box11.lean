module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.box30129_11_gram136

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_11_gram18 : Tree 12 := .split 3 0xb194b4859154 2 8 (-172913095737228) box30129_11_gram19 box30129_11_gram32
private theorem box30129_11_gram18_checked : box30129_11_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram18_run box30129_11_gram18_left_eq box30129_11_gram18_right_eq box30129_11_gram19_checked box30129_11_gram32_checked

def box30129_11_gram4 : Tree 12 := .split 4 0x85baba8585baba85 4 5 (73370335857619) box30129_11_gram5 box30129_11_gram18
private theorem box30129_11_gram4_checked : box30129_11_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram4_run box30129_11_gram4_left_eq box30129_11_gram4_right_eq box30129_11_gram5_checked box30129_11_gram18_checked

def box30129_11_gram3 : Tree 12 := .split 0 0x0 5 8 (-85394599893381) box30129_11_gram4 box30129_11_gram45
private theorem box30129_11_gram3_checked : box30129_11_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram3_run box30129_11_gram3_left_eq box30129_11_gram3_right_eq box30129_11_gram4_checked box30129_11_gram45_checked

def box30129_11_gram64 : Tree 12 := .split 0 0x0 5 8 (-85394599893381) box30129_11_gram65 box30129_11_gram80
private theorem box30129_11_gram64_checked : box30129_11_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram64_run box30129_11_gram64_left_eq box30129_11_gram64_right_eq box30129_11_gram65_checked box30129_11_gram80_checked

def box30129_11_gram2 : Tree 12 := .split 0 0x0 2 8 (-137605077452749) box30129_11_gram3 box30129_11_gram64
private theorem box30129_11_gram2_checked : box30129_11_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram2_run box30129_11_gram2_left_eq box30129_11_gram2_right_eq box30129_11_gram3_checked box30129_11_gram64_checked

def box30129_11_gram1 : Tree 12 := .split 0 0x0 4 5 (117116582792476) box30129_11_gram2 box30129_11_gram91
private theorem box30129_11_gram1_checked : box30129_11_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram1_run box30129_11_gram1_left_eq box30129_11_gram1_right_eq box30129_11_gram2_checked box30129_11_gram91_checked

def box30129_11_gram0 : Tree 12 := .split 4 0x85ba65b282b554a1 2 8 (-66989040883791) box30129_11_gram1 box30129_11_gram136
private theorem box30129_11_gram0_checked : box30129_11_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_start = true :=
  Tree.checkToFrom_split_eq box30129_11_gram0_run box30129_11_gram0_left_eq box30129_11_gram0_right_eq box30129_11_gram1_checked box30129_11_gram136_checked

def box30129_11 : CoherenceTree 12 := .box box30129_11_gram0

theorem box30129_11_checked : box30129_11.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30129_11_gram0)
    box30129_11_start_eq box30129_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
