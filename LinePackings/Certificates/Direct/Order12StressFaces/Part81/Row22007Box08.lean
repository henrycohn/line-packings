module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.box22007_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.box22007_8_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.box22007_8_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.box22007_8_gram32

/-! # Gram checks for row 22007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_8_gram5 : Tree 12 := .split 10 0x3210215354325321502121535321432132102153 0 7 (175225453666542) box22007_8_gram6 box22007_8_gram15
private theorem box22007_8_gram5_checked : box22007_8_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram5_run box22007_8_gram5_left_eq box22007_8_gram5_right_eq box22007_8_gram6_checked box22007_8_gram15_checked

def box22007_8_gram4 : Tree 12 := .split 3 0x213032102153 1 2 (82735117265462) box22007_8_gram5 box22007_8_gram32
private theorem box22007_8_gram4_checked : box22007_8_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram4_run box22007_8_gram4_left_eq box22007_8_gram4_right_eq box22007_8_gram5_checked box22007_8_gram32_checked

def box22007_8_gram0 : Tree 12 := .split 4 0x7490709485319460 0 7 (143338101032177) box22007_8_gram1 box22007_8_gram4
private theorem box22007_8_gram0_checked : box22007_8_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_start = true :=
  Tree.checkToFrom_split_eq box22007_8_gram0_run box22007_8_gram0_left_eq box22007_8_gram0_right_eq box22007_8_gram1_checked box22007_8_gram4_checked

def box22007_8 : CoherenceTree 12 := .box box22007_8_gram0

theorem box22007_8_checked : box22007_8.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22007_8_gram0)
    box22007_8_start_eq box22007_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
