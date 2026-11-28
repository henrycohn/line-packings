module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.box30493_0_gram104

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_0_gram46 : Tree 12 := .split 0 0x0 2 3 (85065168438236) box30493_0_gram47 box30493_0_gram66
private theorem box30493_0_gram46_checked : box30493_0_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram46_run box30493_0_gram46_left_eq box30493_0_gram46_right_eq box30493_0_gram47_checked box30493_0_gram66_checked

def box30493_0_gram45 : Tree 12 := .split 1 0x7032 3 5 (-61246738316794) box30493_0_gram46 box30493_0_gram85
private theorem box30493_0_gram45_checked : box30493_0_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram45_run box30493_0_gram45_left_eq box30493_0_gram45_right_eq box30493_0_gram46_checked box30493_0_gram85_checked

def box30493_0_gram37 : Tree 12 := .split 0 0x0 2 3 (61246738316794) box30493_0_gram38 box30493_0_gram45
private theorem box30493_0_gram37_checked : box30493_0_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram37_run box30493_0_gram37_left_eq box30493_0_gram37_right_eq box30493_0_gram38_checked box30493_0_gram45_checked

def box30493_0_gram1 : Tree 12 := .split 0 0x0 3 5 (-108883598559678) box30493_0_gram2 box30493_0_gram37
private theorem box30493_0_gram1_checked : box30493_0_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram1_run box30493_0_gram1_left_eq box30493_0_gram1_right_eq box30493_0_gram2_checked box30493_0_gram37_checked

def box30493_0_gram0 : Tree 12 := .split 3 0xb275b1655061 2 3 (108883598559678) box30493_0_gram1 box30493_0_gram104
private theorem box30493_0_gram0_checked : box30493_0_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_start = true :=
  Tree.checkToFrom_split_eq box30493_0_gram0_run box30493_0_gram0_left_eq box30493_0_gram0_right_eq box30493_0_gram1_checked box30493_0_gram104_checked

def box30493_0 : CoherenceTree 12 := .box box30493_0_gram0

theorem box30493_0_checked : box30493_0.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30493_0_gram0)
    box30493_0_start_eq box30493_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
