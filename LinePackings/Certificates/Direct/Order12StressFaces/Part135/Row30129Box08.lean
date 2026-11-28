module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.box30129_8_gram128

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_8_gram4 : Tree 12 := .split 0 0x0 4 5 (71693881273668) box30129_8_gram5 box30129_8_gram16
private theorem box30129_8_gram4_checked : box30129_8_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram4_run box30129_8_gram4_left_eq box30129_8_gram4_right_eq box30129_8_gram5_checked box30129_8_gram16_checked

def box30129_8_gram3 : Tree 12 := .split 0 0x0 5 8 (-83567690755010) box30129_8_gram4 box30129_8_gram37
private theorem box30129_8_gram3_checked : box30129_8_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram3_run box30129_8_gram3_left_eq box30129_8_gram3_right_eq box30129_8_gram4_checked box30129_8_gram37_checked

def box30129_8_gram2 : Tree 12 := .split 1 0x4295 2 8 (-134123476592726) box30129_8_gram3 box30129_8_gram50
private theorem box30129_8_gram2_checked : box30129_8_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram2_run box30129_8_gram2_left_eq box30129_8_gram2_right_eq box30129_8_gram3_checked box30129_8_gram50_checked

def box30129_8_gram1 : Tree 12 := .split 0 0x0 4 5 (116833522949415) box30129_8_gram2 box30129_8_gram73
private theorem box30129_8_gram1_checked : box30129_8_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram1_run box30129_8_gram1_left_eq box30129_8_gram1_right_eq box30129_8_gram2_checked box30129_8_gram73_checked

def box30129_8_gram0 : Tree 12 := .split 3 0x85ba82b565b2 2 8 (-61134146884544) box30129_8_gram1 box30129_8_gram128
private theorem box30129_8_gram0_checked : box30129_8_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_start = true :=
  Tree.checkToFrom_split_eq box30129_8_gram0_run box30129_8_gram0_left_eq box30129_8_gram0_right_eq box30129_8_gram1_checked box30129_8_gram128_checked

def box30129_8 : CoherenceTree 12 := .box box30129_8_gram0

theorem box30129_8_checked : box30129_8.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30129_8_gram0)
    box30129_8_start_eq box30129_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
