module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.box27141_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.box27141_9_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.box27141_9_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.box27141_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.box27141_9_gram58

/-! # Gram checks for row 27141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_9_gram23 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-51587614097986) box27141_9_gram24 box27141_9_gram41
private theorem box27141_9_gram23_checked : box27141_9_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram23_run box27141_9_gram23_left_eq box27141_9_gram23_right_eq box27141_9_gram24_checked box27141_9_gram41_checked

def box27141_9_gram22 : Tree 12 := .split 0 0x0 1 6 (162505405643904) box27141_9_gram23 box27141_9_gram58
private theorem box27141_9_gram22_checked : box27141_9_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram22_run box27141_9_gram22_left_eq box27141_9_gram22_right_eq box27141_9_gram23_checked box27141_9_gram58_checked

def box27141_9_gram18 : Tree 12 := .split 1 0xb691 4 6 (-79857821334058) box27141_9_gram19 box27141_9_gram22
private theorem box27141_9_gram18_checked : box27141_9_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram18_run box27141_9_gram18_left_eq box27141_9_gram18_right_eq box27141_9_gram19_checked box27141_9_gram22_checked

def box27141_9_gram0 : Tree 12 := .split 9 0x321064a942a663a4a04398b1b04190412130 1 6 (117528569079968) box27141_9_gram1 box27141_9_gram18
private theorem box27141_9_gram0_checked : box27141_9_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_start = true :=
  Tree.checkToFrom_split_eq box27141_9_gram0_run box27141_9_gram0_left_eq box27141_9_gram0_right_eq box27141_9_gram1_checked box27141_9_gram18_checked

def box27141_9 : CoherenceTree 12 := .box box27141_9_gram0

theorem box27141_9_checked : box27141_9.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27141_9_gram0)
    box27141_9_start_eq box27141_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
