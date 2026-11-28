module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.box27679_7_gram160

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_7_gram50 : Tree 12 := .split 3 0xb38490434031 1 7 (-119654310919030) box27679_7_gram51 box27679_7_gram56
private theorem box27679_7_gram50_checked : box27679_7_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram50_run box27679_7_gram50_left_eq box27679_7_gram50_right_eq box27679_7_gram51_checked box27679_7_gram56_checked

def box27679_7_gram36 : Tree 12 := .split 0 0x0 3 4 (146470171347142) box27679_7_gram37 box27679_7_gram50
private theorem box27679_7_gram36_checked : box27679_7_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram36_run box27679_7_gram36_left_eq box27679_7_gram36_right_eq box27679_7_gram37_checked box27679_7_gram50_checked

def box27679_7_gram34 : Tree 12 := .split 1 0x4031 1 7 (-139355852808280) box27679_7_gram35 box27679_7_gram36
private theorem box27679_7_gram34_checked : box27679_7_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram34_run box27679_7_gram34_left_eq box27679_7_gram34_right_eq box27679_7_gram35_checked box27679_7_gram36_checked

def box27679_7_gram33 : Tree 12 := .split 1 0x8271 3 4 (166561237696087) box27679_7_gram34 box27679_7_gram71
private theorem box27679_7_gram33_checked : box27679_7_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram33_run box27679_7_gram33_left_eq box27679_7_gram33_right_eq box27679_7_gram34_checked box27679_7_gram71_checked

def box27679_7_gram85 : Tree 12 := .split 1 0x5431 1 7 (-80251227140530) box27679_7_gram86 box27679_7_gram99
private theorem box27679_7_gram85_checked : box27679_7_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram85_run box27679_7_gram85_left_eq box27679_7_gram85_right_eq box27679_7_gram86_checked box27679_7_gram99_checked

def box27679_7_gram114 : Tree 12 := .split 0 0x0 1 7 (-80251227140530) box27679_7_gram115 box27679_7_gram130
private theorem box27679_7_gram114_checked : box27679_7_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram114_run box27679_7_gram114_left_eq box27679_7_gram114_right_eq box27679_7_gram115_checked box27679_7_gram130_checked

def box27679_7_gram84 : Tree 12 := .split 0 0x0 3 4 (146470171347142) box27679_7_gram85 box27679_7_gram114
private theorem box27679_7_gram84_checked : box27679_7_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram84_run box27679_7_gram84_left_eq box27679_7_gram84_right_eq box27679_7_gram85_checked box27679_7_gram114_checked

def box27679_7_gram83 : Tree 12 := .split 0 0x0 1 7 (-60549685251280) box27679_7_gram84 box27679_7_gram141
private theorem box27679_7_gram83_checked : box27679_7_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram83_run box27679_7_gram83_left_eq box27679_7_gram83_right_eq box27679_7_gram84_checked box27679_7_gram141_checked

def box27679_7_gram82 : Tree 12 := .split 0 0x0 3 4 (166561237696087) box27679_7_gram83 box27679_7_gram160
private theorem box27679_7_gram82_checked : box27679_7_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram82_run box27679_7_gram82_left_eq box27679_7_gram82_right_eq box27679_7_gram83_checked box27679_7_gram160_checked

def box27679_7_gram32 : Tree 12 := .split 1 0xb384 1 7 (-99952769029780) box27679_7_gram33 box27679_7_gram82
private theorem box27679_7_gram32_checked : box27679_7_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram32_run box27679_7_gram32_left_eq box27679_7_gram32_right_eq box27679_7_gram33_checked box27679_7_gram82_checked

def box27679_7_gram0 : Tree 12 := .split 10 0x32102130321021303210a8b4b184756371638531 3 4 (126379104998198) box27679_7_gram1 box27679_7_gram32
private theorem box27679_7_gram0_checked : box27679_7_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_start = true :=
  Tree.checkToFrom_split_eq box27679_7_gram0_run box27679_7_gram0_left_eq box27679_7_gram0_right_eq box27679_7_gram1_checked box27679_7_gram32_checked

def box27679_7 : CoherenceTree 12 := .box box27679_7_gram0

theorem box27679_7_checked : box27679_7.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27679_7_gram0)
    box27679_7_start_eq box27679_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
