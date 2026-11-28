module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.box27758_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.box27758_12_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.box27758_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.box27758_12_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.box27758_12_gram126

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27758_12_gram35 : Tree 12 := .split 0 0x0 4 6 (-75137100611486) box27758_12_gram36 box27758_12_gram59
private theorem box27758_12_gram35_checked : box27758_12_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram35_run box27758_12_gram35_left_eq box27758_12_gram35_right_eq box27758_12_gram36_checked box27758_12_gram59_checked

def box27758_12_gram94 : Tree 12 := .split 0 0x0 4 6 (-75137100611486) box27758_12_gram95 box27758_12_gram126
private theorem box27758_12_gram94_checked : box27758_12_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram94_run box27758_12_gram94_left_eq box27758_12_gram94_right_eq box27758_12_gram95_checked box27758_12_gram126_checked

def box27758_12_gram34 : Tree 12 := .split 0 0x0 1 9 (131919912123289) box27758_12_gram35 box27758_12_gram94
private theorem box27758_12_gram34_checked : box27758_12_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram34_run box27758_12_gram34_left_eq box27758_12_gram34_right_eq box27758_12_gram35_checked box27758_12_gram94_checked

def box27758_12_gram0 : Tree 12 := .split 3 0xb39891538531 4 6 (-119621583717204) box27758_12_gram1 box27758_12_gram34
private theorem box27758_12_gram0_checked : box27758_12_gram0.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_start = true :=
  Tree.checkToFrom_split_eq box27758_12_gram0_run box27758_12_gram0_left_eq box27758_12_gram0_right_eq box27758_12_gram1_checked box27758_12_gram34_checked

def box27758_12 : CoherenceTree 12 := .box box27758_12_gram0

theorem box27758_12_checked : box27758_12.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27758Pattern) (s := row27758Orientation.signs) (cuts := row27758Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27758_12_gram0)
    box27758_12_start_eq box27758_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
