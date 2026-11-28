module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.box30612_8_gram74

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30612_8_gram27 : Tree 12 := .split 1 0x82a7 8 9 (92944708016892) box30612_8_gram28 box30612_8_gram47
private theorem box30612_8_gram27_checked : box30612_8_gram27.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram27_run box30612_8_gram27_left_eq box30612_8_gram27_right_eq box30612_8_gram28_checked box30612_8_gram47_checked

def box30612_8_gram26 : Tree 12 := .split 0 0x0 8 10 (-93977199178330) box30612_8_gram27 box30612_8_gram56
private theorem box30612_8_gram26_checked : box30612_8_gram26.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram26_run box30612_8_gram26_left_eq box30612_8_gram26_right_eq box30612_8_gram27_checked box30612_8_gram56_checked

def box30612_8_gram24 : Tree 12 := .split 0 0x0 8 9 (71921929329129) box30612_8_gram25 box30612_8_gram26
private theorem box30612_8_gram24_checked : box30612_8_gram24.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram24_run box30612_8_gram24_left_eq box30612_8_gram24_right_eq box30612_8_gram25_checked box30612_8_gram26_checked

def box30612_8_gram23 : Tree 12 := .split 0 0x0 8 10 (-72610256770087) box30612_8_gram24 box30612_8_gram73
private theorem box30612_8_gram23_checked : box30612_8_gram23.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram23_run box30612_8_gram23_left_eq box30612_8_gram23_right_eq box30612_8_gram24_checked box30612_8_gram73_checked

def box30612_8_gram22 : Tree 12 := .split 0 0x0 8 9 (113967486704656) box30612_8_gram23 box30612_8_gram74
private theorem box30612_8_gram22_checked : box30612_8_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram22_run box30612_8_gram22_left_eq box30612_8_gram22_right_eq box30612_8_gram23_checked box30612_8_gram74_checked

def box30612_8_gram0 : Tree 12 := .split 7 0xa297914395b24061403131603140 8 10 (-115344141586572) box30612_8_gram1 box30612_8_gram22
private theorem box30612_8_gram0_checked : box30612_8_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_start = true :=
  Tree.checkToFrom_split_eq box30612_8_gram0_run box30612_8_gram0_left_eq box30612_8_gram0_right_eq box30612_8_gram1_checked box30612_8_gram22_checked

def box30612_8 : CoherenceTree 12 := .box box30612_8_gram0

theorem box30612_8_checked : box30612_8.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30612_8_gram0)
    box30612_8_start_eq box30612_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
