module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.box27034_0_gram344

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_0_gram165 : Tree 12 := .split 1 0x6120 4 6 (-108883598559678) box27034_0_gram166 box27034_0_gram239
private theorem box27034_0_gram165_checked : box27034_0_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram165_run box27034_0_gram165_left_eq box27034_0_gram165_right_eq box27034_0_gram166_checked box27034_0_gram239_checked

def box27034_0_gram85 : Tree 12 := .split 0 0x0 0 6 (108883598559678) box27034_0_gram86 box27034_0_gram165
private theorem box27034_0_gram85_checked : box27034_0_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram84_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram85_run box27034_0_gram85_left_eq box27034_0_gram85_right_eq box27034_0_gram86_checked box27034_0_gram165_checked

def box27034_0_gram280 : Tree 12 := .split 0 0x0 0 6 (108883598559678) box27034_0_gram281 box27034_0_gram344
private theorem box27034_0_gram280_checked : box27034_0_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram280_run box27034_0_gram280_left_eq box27034_0_gram280_right_eq box27034_0_gram281_checked box27034_0_gram344_checked

def box27034_0_gram84 : Tree 12 := .split 0 0x0 0 11 (108390407756530) box27034_0_gram85 box27034_0_gram280
private theorem box27034_0_gram84_checked : box27034_0_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram84_run box27034_0_gram84_left_eq box27034_0_gram84_right_eq box27034_0_gram85_checked box27034_0_gram280_checked

def box27034_0_gram0 : Tree 12 := .split 10 0x4210321021303210213032102130321021303210 0 11 (12623496467615) box27034_0_gram1 box27034_0_gram84
private theorem box27034_0_gram0_checked : box27034_0_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_start = true :=
  Tree.checkToFrom_split_eq box27034_0_gram0_run box27034_0_gram0_left_eq box27034_0_gram0_right_eq box27034_0_gram1_checked box27034_0_gram84_checked

def box27034_0 : CoherenceTree 12 := .box box27034_0_gram0

theorem box27034_0_checked : box27034_0.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27034_0_gram0)
    box27034_0_start_eq box27034_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
