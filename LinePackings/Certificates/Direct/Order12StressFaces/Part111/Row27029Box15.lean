module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.box27029_15_gram112

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_15_gram55 : Tree 12 := .split 0 0x0 1 11 (109499246756312) box27029_15_gram56 box27029_15_gram65
private theorem box27029_15_gram55_checked : box27029_15_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram55_run box27029_15_gram55_left_eq box27029_15_gram55_right_eq box27029_15_gram56_checked box27029_15_gram65_checked

def box27029_15_gram25 : Tree 12 := .split 0 0x0 3 11 (-62516761348956) box27029_15_gram26 box27029_15_gram55
private theorem box27029_15_gram25_checked : box27029_15_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram25_run box27029_15_gram25_left_eq box27029_15_gram25_right_eq box27029_15_gram26_checked box27029_15_gram55_checked

def box27029_15_gram17 : Tree 12 := .split 0 0x0 1 11 (89459324577687) box27029_15_gram18 box27029_15_gram25
private theorem box27029_15_gram17_checked : box27029_15_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram17_run box27029_15_gram17_left_eq box27029_15_gram17_right_eq box27029_15_gram18_checked box27029_15_gram25_checked

def box27029_15_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-95157150744309) box27029_15_gram2 box27029_15_gram17
private theorem box27029_15_gram1_checked : box27029_15_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram1_run box27029_15_gram1_left_eq box27029_15_gram1_right_eq box27029_15_gram2_checked box27029_15_gram17_checked

def box27029_15_gram83 : Tree 12 := .split 3 0xa17571b5b051 3 11 (-51486927209986) box27029_15_gram84 box27029_15_gram93
private theorem box27029_15_gram83_checked : box27029_15_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram83_run box27029_15_gram83_left_eq box27029_15_gram83_right_eq box27029_15_gram84_checked box27029_15_gram93_checked

def box27029_15_gram82 : Tree 12 := .split 0 0x0 1 11 (169619013292188) box27029_15_gram83 box27029_15_gram112
private theorem box27029_15_gram82_checked : box27029_15_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram82_run box27029_15_gram82_left_eq box27029_15_gram82_right_eq box27029_15_gram83_checked box27029_15_gram112_checked

def box27029_15_gram80 : Tree 12 := .split 2 0x61b5b781 3 11 (-73097482466370) box27029_15_gram81 box27029_15_gram82
private theorem box27029_15_gram80_checked : box27029_15_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram80_run box27029_15_gram80_left_eq box27029_15_gram80_right_eq box27029_15_gram81_checked box27029_15_gram82_checked

def box27029_15_gram0 : Tree 12 := .split 10 0x54103210a3b59265b352b152b052827150212150 1 11 (129539168934938) box27029_15_gram1 box27029_15_gram80
private theorem box27029_15_gram0_checked : box27029_15_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_start = true :=
  Tree.checkToFrom_split_eq box27029_15_gram0_run box27029_15_gram0_left_eq box27029_15_gram0_right_eq box27029_15_gram1_checked box27029_15_gram80_checked

def box27029_15 : CoherenceTree 12 := .box box27029_15_gram0

theorem box27029_15_checked : box27029_15.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27029_15_gram0)
    box27029_15_start_eq box27029_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
