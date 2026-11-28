module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.box29512_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.box29512_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.box29512_9_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.box29512_9_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.box29512_9_gram94

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_9_gram43 : Tree 12 := .split 0 0x0 0 8 (162505405643904) box29512_9_gram44 box29512_9_gram51
private theorem box29512_9_gram43_checked : box29512_9_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram43_run box29512_9_gram43_left_eq box29512_9_gram43_right_eq box29512_9_gram44_checked box29512_9_gram51_checked

def box29512_9_gram42 : Tree 12 := .split 0 0x0 4 8 (-69358615698396) box29512_9_gram43 box29512_9_gram94
private theorem box29512_9_gram42_checked : box29512_9_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram42_run box29512_9_gram42_left_eq box29512_9_gram42_right_eq box29512_9_gram43_checked box29512_9_gram94_checked

def box29512_9_gram40 : Tree 12 := .split 0 0x0 0 8 (117528569079968) box29512_9_gram41 box29512_9_gram42
private theorem box29512_9_gram40_checked : box29512_9_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram40_run box29512_9_gram40_left_eq box29512_9_gram40_right_eq box29512_9_gram41_checked box29512_9_gram42_checked

def box29512_9_gram0 : Tree 12 := .split 9 0xa740a98654a3a04342703270734071407310 4 8 (-115399824534878) box29512_9_gram1 box29512_9_gram40
private theorem box29512_9_gram0_checked : box29512_9_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_start = true :=
  Tree.checkToFrom_split_eq box29512_9_gram0_run box29512_9_gram0_left_eq box29512_9_gram0_right_eq box29512_9_gram1_checked box29512_9_gram40_checked

def box29512_9 : CoherenceTree 12 := .box box29512_9_gram0

theorem box29512_9_checked : box29512_9.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29512_9_gram0)
    box29512_9_start_eq box29512_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
