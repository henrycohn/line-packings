module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.box27679_6_gram148

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_6_gram32 : Tree 12 := .split 0 0x0 3 4 (145955191433003) box27679_6_gram33 box27679_6_gram44
private theorem box27679_6_gram32_checked : box27679_6_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram32_run box27679_6_gram32_left_eq box27679_6_gram32_right_eq box27679_6_gram33_checked box27679_6_gram44_checked

def box27679_6_gram30 : Tree 12 := .split 1 0x4031 1 7 (-140466102525514) box27679_6_gram31 box27679_6_gram32
private theorem box27679_6_gram30_checked : box27679_6_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram30_run box27679_6_gram30_left_eq box27679_6_gram30_right_eq box27679_6_gram31_checked box27679_6_gram32_checked

def box27679_6_gram29 : Tree 12 := .split 0 0x0 3 4 (166094772451016) box27679_6_gram30 box27679_6_gram61
private theorem box27679_6_gram29_checked : box27679_6_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram29_run box27679_6_gram29_left_eq box27679_6_gram29_right_eq box27679_6_gram30_checked box27679_6_gram61_checked

def box27679_6_gram75 : Tree 12 := .split 1 0x5431 1 7 (-80265105305746) box27679_6_gram76 box27679_6_gram87
private theorem box27679_6_gram75_checked : box27679_6_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram75_run box27679_6_gram75_left_eq box27679_6_gram75_right_eq box27679_6_gram76_checked box27679_6_gram87_checked

def box27679_6_gram74 : Tree 12 := .split 0 0x0 3 4 (145955191433003) box27679_6_gram75 box27679_6_gram102
private theorem box27679_6_gram74_checked : box27679_6_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram74_run box27679_6_gram74_left_eq box27679_6_gram74_right_eq box27679_6_gram75_checked box27679_6_gram102_checked

def box27679_6_gram73 : Tree 12 := .split 3 0xb184b0838043 1 7 (-60198106232490) box27679_6_gram74 box27679_6_gram129
private theorem box27679_6_gram73_checked : box27679_6_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram73_run box27679_6_gram73_left_eq box27679_6_gram73_right_eq box27679_6_gram74_checked box27679_6_gram129_checked

def box27679_6_gram72 : Tree 12 := .split 0 0x0 3 4 (166094772451016) box27679_6_gram73 box27679_6_gram148
private theorem box27679_6_gram72_checked : box27679_6_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram72_run box27679_6_gram72_left_eq box27679_6_gram72_right_eq box27679_6_gram73_checked box27679_6_gram148_checked

def box27679_6_gram28 : Tree 12 := .split 1 0xb384 1 7 (-100332104379002) box27679_6_gram29 box27679_6_gram72
private theorem box27679_6_gram28_checked : box27679_6_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram28_run box27679_6_gram28_left_eq box27679_6_gram28_right_eq box27679_6_gram29_checked box27679_6_gram72_checked

def box27679_6_gram0 : Tree 12 := .split 9 0x321021303210a8b475637163853121303210 3 4 (125815610414990) box27679_6_gram1 box27679_6_gram28
private theorem box27679_6_gram0_checked : box27679_6_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_start = true :=
  Tree.checkToFrom_split_eq box27679_6_gram0_run box27679_6_gram0_left_eq box27679_6_gram0_right_eq box27679_6_gram1_checked box27679_6_gram28_checked

def box27679_6 : CoherenceTree 12 := .box box27679_6_gram0

theorem box27679_6_checked : box27679_6.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27679_6_gram0)
    box27679_6_start_eq box27679_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
