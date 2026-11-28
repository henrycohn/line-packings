module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.box27785_8_gram50

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_8_gram22 : Tree 12 := .split 3 0xb193b3849143 4 8 (-86499724861442) box27785_8_gram23 box27785_8_gram32
private theorem box27785_8_gram22_checked : box27785_8_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram22_run box27785_8_gram22_left_eq box27785_8_gram22_right_eq box27785_8_gram23_checked box27785_8_gram32_checked

def box27785_8_gram12 : Tree 12 := .split 0 0x0 3 4 (86176201000343) box27785_8_gram13 box27785_8_gram22
private theorem box27785_8_gram12_checked : box27785_8_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram12_run box27785_8_gram12_left_eq box27785_8_gram12_right_eq box27785_8_gram13_checked box27785_8_gram22_checked

def box27785_8_gram11 : Tree 12 := .split 0 0x0 4 8 (-65076828040325) box27785_8_gram12 box27785_8_gram49
private theorem box27785_8_gram11_checked : box27785_8_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram11_run box27785_8_gram11_left_eq box27785_8_gram11_right_eq box27785_8_gram12_checked box27785_8_gram49_checked

def box27785_8_gram10 : Tree 12 := .split 0 0x0 3 4 (125577395076832) box27785_8_gram11 box27785_8_gram50
private theorem box27785_8_gram10_checked : box27785_8_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram10_run box27785_8_gram10_left_eq box27785_8_gram10_right_eq box27785_8_gram11_checked box27785_8_gram50_checked

def box27785_8_gram0 : Tree 12 := .split 10 0x321076b221303210b27676b28430213082714390 4 8 (-107922621682558) box27785_8_gram1 box27785_8_gram10
private theorem box27785_8_gram0_checked : box27785_8_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_start = true :=
  Tree.checkToFrom_split_eq box27785_8_gram0_run box27785_8_gram0_left_eq box27785_8_gram0_right_eq box27785_8_gram1_checked box27785_8_gram10_checked

def box27785_8 : CoherenceTree 12 := .box box27785_8_gram0

theorem box27785_8_checked : box27785_8.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27785_8_gram0)
    box27785_8_start_eq box27785_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
