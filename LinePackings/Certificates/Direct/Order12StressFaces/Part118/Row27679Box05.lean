module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.box27679_5_gram146

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_5_gram16 : Tree 12 := .split 1 0x5431 1 7 (-121107330360644) box27679_5_gram17 box27679_5_gram26
private theorem box27679_5_gram16_checked : box27679_5_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram16_run box27679_5_gram16_left_eq box27679_5_gram16_right_eq box27679_5_gram17_checked box27679_5_gram26_checked

def box27679_5_gram15 : Tree 12 := .split 0 0x0 3 4 (165628955677366) box27679_5_gram16 box27679_5_gram47
private theorem box27679_5_gram15_checked : box27679_5_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram15_run box27679_5_gram15_left_eq box27679_5_gram15_right_eq box27679_5_gram16_checked box27679_5_gram47_checked

def box27679_5_gram13 : Tree 12 := .split 2 0xb3847341 1 7 (-141532085585235) box27679_5_gram14 box27679_5_gram15
private theorem box27679_5_gram13_checked : box27679_5_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram13_run box27679_5_gram13_left_eq box27679_5_gram13_right_eq box27679_5_gram14_checked box27679_5_gram15_checked

def box27679_5_gram1 : Tree 12 := .split 2 0x91748271 3 4 (125253412774622) box27679_5_gram2 box27679_5_gram13
private theorem box27679_5_gram1_checked : box27679_5_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram1_run box27679_5_gram1_left_eq box27679_5_gram1_right_eq box27679_5_gram2_checked box27679_5_gram13_checked

def box27679_5_gram80 : Tree 12 := .split 1 0xb184 1 7 (-80257819911461) box27679_5_gram81 box27679_5_gram106
private theorem box27679_5_gram80_checked : box27679_5_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram80_run box27679_5_gram80_left_eq box27679_5_gram80_right_eq box27679_5_gram81_checked box27679_5_gram106_checked

def box27679_5_gram79 : Tree 12 := .split 0 0x0 3 4 (165628955677366) box27679_5_gram80 box27679_5_gram129
private theorem box27679_5_gram79_checked : box27679_5_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram79_run box27679_5_gram79_left_eq box27679_5_gram79_right_eq box27679_5_gram80_checked box27679_5_gram129_checked

def box27679_5_gram78 : Tree 12 := .split 1 0xb384 1 7 (-59833064686869) box27679_5_gram79 box27679_5_gram146
private theorem box27679_5_gram78_checked : box27679_5_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram78_run box27679_5_gram78_left_eq box27679_5_gram78_right_eq box27679_5_gram79_checked box27679_5_gram146_checked

def box27679_5_gram56 : Tree 12 := .split 0 0x0 3 4 (125253412774622) box27679_5_gram57 box27679_5_gram78
private theorem box27679_5_gram56_checked : box27679_5_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram56_run box27679_5_gram56_left_eq box27679_5_gram56_right_eq box27679_5_gram57_checked box27679_5_gram78_checked

def box27679_5_gram0 : Tree 12 := .split 9 0x321021303210213032102130756371638531 1 7 (-100682575136052) box27679_5_gram1 box27679_5_gram56
private theorem box27679_5_gram0_checked : box27679_5_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_start = true :=
  Tree.checkToFrom_split_eq box27679_5_gram0_run box27679_5_gram0_left_eq box27679_5_gram0_right_eq box27679_5_gram1_checked box27679_5_gram56_checked

def box27679_5 : CoherenceTree 12 := .box box27679_5_gram0

theorem box27679_5_checked : box27679_5.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27679_5_gram0)
    box27679_5_start_eq box27679_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
