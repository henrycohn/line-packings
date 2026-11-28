module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.box27696_14_gram98

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_14_gram19 : Tree 12 := .split 0 0x0 7 11 (-88729030428164) box27696_14_gram20 box27696_14_gram35
private theorem box27696_14_gram19_checked : box27696_14_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram19_run box27696_14_gram19_left_eq box27696_14_gram19_right_eq box27696_14_gram20_checked box27696_14_gram35_checked

def box27696_14_gram50 : Tree 12 := .split 0 0x0 7 11 (-98537806840591) box27696_14_gram51 box27696_14_gram58
private theorem box27696_14_gram50_checked : box27696_14_gram50.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram50_run box27696_14_gram50_left_eq box27696_14_gram50_right_eq box27696_14_gram51_checked box27696_14_gram58_checked

def box27696_14_gram49 : Tree 12 := .split 0 0x0 6 7 (78836956046631) box27696_14_gram50 box27696_14_gram65
private theorem box27696_14_gram49_checked : box27696_14_gram49.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram49_run box27696_14_gram49_left_eq box27696_14_gram49_right_eq box27696_14_gram50_checked box27696_14_gram65_checked

def box27696_14_gram74 : Tree 12 := .split 1 0xa8b7 6 7 (78836956046631) box27696_14_gram75 box27696_14_gram86
private theorem box27696_14_gram74_checked : box27696_14_gram74.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram74_run box27696_14_gram74_left_eq box27696_14_gram74_right_eq box27696_14_gram75_checked box27696_14_gram86_checked

def box27696_14_gram48 : Tree 12 := .split 0 0x0 7 11 (-88729030428164) box27696_14_gram49 box27696_14_gram74
private theorem box27696_14_gram48_checked : box27696_14_gram48.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram48_run box27696_14_gram48_left_eq box27696_14_gram48_right_eq box27696_14_gram49_checked box27696_14_gram74_checked

def box27696_14_gram18 : Tree 12 := .split 0 0x0 6 7 (62516761348955) box27696_14_gram19 box27696_14_gram48
private theorem box27696_14_gram18_checked : box27696_14_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram18_run box27696_14_gram18_left_eq box27696_14_gram18_right_eq box27696_14_gram19_checked box27696_14_gram48_checked

def box27696_14_gram17 : Tree 12 := .split 0 0x0 7 11 (-69111477603310) box27696_14_gram18 box27696_14_gram97
private theorem box27696_14_gram17_checked : box27696_14_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram17_run box27696_14_gram17_left_eq box27696_14_gram17_right_eq box27696_14_gram18_checked box27696_14_gram97_checked

def box27696_14_gram16 : Tree 12 := .split 0 0x0 6 7 (95157150744308) box27696_14_gram17 box27696_14_gram98
private theorem box27696_14_gram16_checked : box27696_14_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram16_run box27696_14_gram16_left_eq box27696_14_gram16_right_eq box27696_14_gram17_checked box27696_14_gram98_checked

def box27696_14_gram0 : Tree 12 := .split 6 0xa695b1846184856364818531 7 11 (-108346583253018) box27696_14_gram1 box27696_14_gram16
private theorem box27696_14_gram0_checked : box27696_14_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_start = true :=
  Tree.checkToFrom_split_eq box27696_14_gram0_run box27696_14_gram0_left_eq box27696_14_gram0_right_eq box27696_14_gram1_checked box27696_14_gram16_checked

def box27696_14 : CoherenceTree 12 := .box box27696_14_gram0

theorem box27696_14_checked : box27696_14.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27696_14_gram0)
    box27696_14_start_eq box27696_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
