module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.box21891_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.box21891_8_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.box21891_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.box21891_8_gram42

/-! # Gram checks for row 21891 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_8_gram11 : Tree 12 := .split 0 0x0 1 2 (82823728028914) box21891_8_gram12 box21891_8_gram29
private theorem box21891_8_gram11_checked : box21891_8_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram11_run box21891_8_gram11_left_eq box21891_8_gram11_right_eq box21891_8_gram12_checked box21891_8_gram29_checked

def box21891_8_gram10 : Tree 12 := .split 0 0x0 2 4 (-64375928528482) box21891_8_gram11 box21891_8_gram42
private theorem box21891_8_gram10_checked : box21891_8_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram10_run box21891_8_gram10_left_eq box21891_8_gram10_right_eq box21891_8_gram11_checked box21891_8_gram42_checked

def box21891_8_gram0 : Tree 12 := .split 1 0x8531 2 4 (-106520822658872) box21891_8_gram1 box21891_8_gram10
private theorem box21891_8_gram0_checked : box21891_8_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_start = true :=
  Tree.checkToFrom_split_eq box21891_8_gram0_run box21891_8_gram0_left_eq box21891_8_gram0_right_eq box21891_8_gram1_checked box21891_8_gram10_checked

def box21891_8 : CoherenceTree 12 := .box box21891_8_gram0

theorem box21891_8_checked : box21891_8.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21891_8_gram0)
    box21891_8_start_eq box21891_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
