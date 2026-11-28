module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.box11663_8_gram122

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_8_gram67 : Tree 12 := .split 1 0x96b8 0 11 (97628811738635) box11663_8_gram68 box11663_8_gram77
private theorem box11663_8_gram67_checked : box11663_8_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram67_run box11663_8_gram67_left_eq box11663_8_gram67_right_eq box11663_8_gram68_checked box11663_8_gram77_checked

def box11663_8_gram66 : Tree 12 := .split 1 0xb263 8 11 (-68451477373796) box11663_8_gram67 box11663_8_gram90
private theorem box11663_8_gram66_checked : box11663_8_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram66_run box11663_8_gram66_left_eq box11663_8_gram66_right_eq box11663_8_gram67_checked box11663_8_gram90_checked

def box11663_8_gram50 : Tree 12 := .split 0 0x0 3 11 (68451477373796) box11663_8_gram51 box11663_8_gram66
private theorem box11663_8_gram50_checked : box11663_8_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram50_run box11663_8_gram50_left_eq box11663_8_gram50_right_eq box11663_8_gram51_checked box11663_8_gram66_checked

def box11663_8_gram49 : Tree 12 := .split 0 0x0 0 11 (134123476592726) box11663_8_gram50 box11663_8_gram95
private theorem box11663_8_gram49_checked : box11663_8_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram49_run box11663_8_gram49_left_eq box11663_8_gram49_right_eq box11663_8_gram50_checked box11663_8_gram95_checked

def box11663_8_gram31 : Tree 12 := .split 0 0x0 8 11 (-114671920349500) box11663_8_gram32 box11663_8_gram49
private theorem box11663_8_gram31_checked : box11663_8_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram31_run box11663_8_gram31_left_eq box11663_8_gram31_right_eq box11663_8_gram32_checked box11663_8_gram49_checked

def box11663_8_gram30 : Tree 12 := .split 0 0x0 3 11 (114671920349500) box11663_8_gram31 box11663_8_gram122
private theorem box11663_8_gram30_checked : box11663_8_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram30_run box11663_8_gram30_left_eq box11663_8_gram30_right_eq box11663_8_gram31_checked box11663_8_gram122_checked

def box11663_8_gram0 : Tree 12 := .split 11 0x95a4b4a99687a49595a47263b0636032904140313260 0 11 (61134146884544) box11663_8_gram1 box11663_8_gram30
private theorem box11663_8_gram0_checked : box11663_8_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_start = true :=
  Tree.checkToFrom_split_eq box11663_8_gram0_run box11663_8_gram0_left_eq box11663_8_gram0_right_eq box11663_8_gram1_checked box11663_8_gram30_checked

def box11663_8 : CoherenceTree 12 := .box box11663_8_gram0

theorem box11663_8_checked : box11663_8.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11663_8_gram0)
    box11663_8_start_eq box11663_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
