module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.box27141_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.box27141_8_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.box27141_8_gram24

/-! # Gram checks for row 27141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_8_gram18 : Tree 12 := .split 2 0x86b9b691 4 6 (-79430850820638) box27141_8_gram19 box27141_8_gram24
private theorem box27141_8_gram18_checked : box27141_8_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram18_run box27141_8_gram18_left_eq box27141_8_gram18_right_eq box27141_8_gram19_checked box27141_8_gram24_checked

def box27141_8_gram0 : Tree 12 := .split 11 0x8672321042a663a4a04376a298b1b041904121303210 1 6 (116833522949415) box27141_8_gram1 box27141_8_gram18
private theorem box27141_8_gram0_checked : box27141_8_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_start = true :=
  Tree.checkToFrom_split_eq box27141_8_gram0_run box27141_8_gram0_left_eq box27141_8_gram0_right_eq box27141_8_gram1_checked box27141_8_gram18_checked

def box27141_8 : CoherenceTree 12 := .box box27141_8_gram0

theorem box27141_8_checked : box27141_8.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27141_8_gram0)
    box27141_8_start_eq box27141_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
