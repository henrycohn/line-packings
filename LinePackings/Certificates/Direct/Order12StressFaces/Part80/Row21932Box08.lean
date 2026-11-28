module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.box21932_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.box21932_8_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.box21932_8_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.box21932_8_gram50

/-! # Gram checks for row 21932 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_8_gram15 : Tree 12 := .split 0 0x0 1 2 (82823728028914) box21932_8_gram16 box21932_8_gram35
private theorem box21932_8_gram15_checked : box21932_8_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram15_run box21932_8_gram15_left_eq box21932_8_gram15_right_eq box21932_8_gram16_checked box21932_8_gram35_checked

def box21932_8_gram14 : Tree 12 := .split 0 0x0 2 4 (-64375928528482) box21932_8_gram15 box21932_8_gram50
private theorem box21932_8_gram14_checked : box21932_8_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram14_run box21932_8_gram14_left_eq box21932_8_gram14_right_eq box21932_8_gram15_checked box21932_8_gram50_checked

def box21932_8_gram0 : Tree 12 := .split 2 0x85319460 2 4 (-106520822658872) box21932_8_gram1 box21932_8_gram14
private theorem box21932_8_gram0_checked : box21932_8_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_start = true :=
  Tree.checkToFrom_split_eq box21932_8_gram0_run box21932_8_gram0_left_eq box21932_8_gram0_right_eq box21932_8_gram1_checked box21932_8_gram14_checked

def box21932_8 : CoherenceTree 12 := .box box21932_8_gram0

theorem box21932_8_checked : box21932_8.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21932_8_gram0)
    box21932_8_start_eq box21932_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
