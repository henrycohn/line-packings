module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.box27654_15_gram94

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_15_gram38 : Tree 12 := .split 0 0x0 1 7 (-79321912108394) box27654_15_gram39 box27654_15_gram68
private theorem box27654_15_gram38_checked : box27654_15_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram38_run box27654_15_gram38_left_eq box27654_15_gram38_right_eq box27654_15_gram39_checked box27654_15_gram68_checked

def box27654_15_gram26 : Tree 12 := .split 0 0x0 0 7 (101612142261832) box27654_15_gram27 box27654_15_gram38
private theorem box27654_15_gram26_checked : box27654_15_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram26_run box27654_15_gram26_left_eq box27654_15_gram26_right_eq box27654_15_gram27_checked box27654_15_gram38_checked

def box27654_15_gram25 : Tree 12 := .split 0 0x0 1 7 (-62840065390130) box27654_15_gram26 box27654_15_gram93
private theorem box27654_15_gram25_checked : box27654_15_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram25_run box27654_15_gram25_left_eq box27654_15_gram25_right_eq box27654_15_gram26_checked box27654_15_gram93_checked

def box27654_15_gram23 : Tree 12 := .split 2 0x95745471 0 7 (82322850423057) box27654_15_gram24 box27654_15_gram25
private theorem box27654_15_gram23_checked : box27654_15_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram23_run box27654_15_gram23_left_eq box27654_15_gram23_right_eq box27654_15_gram24_checked box27654_15_gram25_checked

def box27654_15_gram1 : Tree 12 := .split 1 0x8072 1 7 (-95803758826657) box27654_15_gram2 box27654_15_gram23
private theorem box27654_15_gram1_checked : box27654_15_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram1_run box27654_15_gram1_left_eq box27654_15_gram1_right_eq box27654_15_gram2_checked box27654_15_gram23_checked

def box27654_15_gram0 : Tree 12 := .split 5 0xb5a27182a152a0528531 0 7 (120901434100608) box27654_15_gram1 box27654_15_gram94
private theorem box27654_15_gram0_checked : box27654_15_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_start = true :=
  Tree.checkToFrom_split_eq box27654_15_gram0_run box27654_15_gram0_left_eq box27654_15_gram0_right_eq box27654_15_gram1_checked box27654_15_gram94_checked

def box27654_15 : CoherenceTree 12 := .box box27654_15_gram0

theorem box27654_15_checked : box27654_15.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27654_15_gram0)
    box27654_15_start_eq box27654_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
