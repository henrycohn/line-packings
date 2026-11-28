module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.box30327_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.box30327_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.box30327_15_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.box30327_15_gram60

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30327_15_gram30 : Tree 12 := .split 0 0x0 0 5 (164743236225479) box30327_15_gram31 box30327_15_gram60
private theorem box30327_15_gram30_checked : box30327_15_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram30_run box30327_15_gram30_left_eq box30327_15_gram30_right_eq box30327_15_gram31_checked box30327_15_gram60_checked

def box30327_15_gram18 : Tree 12 := .split 1 0x4051 0 8 (119787614801520) box30327_15_gram19 box30327_15_gram30
private theorem box30327_15_gram18_checked : box30327_15_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram18_run box30327_15_gram18_left_eq box30327_15_gram18_right_eq box30327_15_gram19_checked box30327_15_gram30_checked

def box30327_15_gram0 : Tree 12 := .split 7 0x218553b8a3b781b582a542a595a4 0 5 (119787614801520) box30327_15_gram1 box30327_15_gram18
private theorem box30327_15_gram0_checked : box30327_15_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_start = true :=
  Tree.checkToFrom_split_eq box30327_15_gram0_run box30327_15_gram0_left_eq box30327_15_gram0_right_eq box30327_15_gram1_checked box30327_15_gram18_checked

def box30327_15 : CoherenceTree 12 := .box box30327_15_gram0

theorem box30327_15_checked : box30327_15.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30327_15_gram0)
    box30327_15_start_eq box30327_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
