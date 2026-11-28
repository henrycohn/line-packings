module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.box27943_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.box27943_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.box27943_15_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.box27943_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.box27943_15_gram26

/-! # Gram checks for row 27943 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27943_15_gram4 : Tree 12 := .split 2 0xa89398b3 1 11 (55128903811904) box27943_15_gram5 box27943_15_gram22
private theorem box27943_15_gram4_checked : box27943_15_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_15_gram4_run box27943_15_gram4_left_eq box27943_15_gram4_right_eq box27943_15_gram5_checked box27943_15_gram22_checked

def box27943_15_gram2 : Tree 12 := .split 1 0x85b1 3 11 (-164743236225480) box27943_15_gram3 box27943_15_gram4
private theorem box27943_15_gram2_checked : box27943_15_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram2_run box27943_15_gram2_left_eq box27943_15_gram2_right_eq box27943_15_gram3_checked box27943_15_gram4_checked

def box27943_15_gram1 : Tree 12 := .split 6 0xa15363a9a395a3b961b5b183 1 11 (80381435670207) box27943_15_gram2 box27943_15_gram25
private theorem box27943_15_gram1_checked : box27943_15_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram1_run box27943_15_gram1_left_eq box27943_15_gram1_right_eq box27943_15_gram2_checked box27943_15_gram25_checked

def box27943_15_gram0 : Tree 12 := .split 5 0x2130321021303210ba95 3 11 (-119787614801521) box27943_15_gram1 box27943_15_gram26
private theorem box27943_15_gram0_checked : box27943_15_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_start = true :=
  Tree.checkToFrom_split_eq box27943_15_gram0_run box27943_15_gram0_left_eq box27943_15_gram0_right_eq box27943_15_gram1_checked box27943_15_gram26_checked

def box27943_15 : CoherenceTree 12 := .box box27943_15_gram0

theorem box27943_15_checked : box27943_15.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27943_15_gram0)
    box27943_15_start_eq box27943_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
