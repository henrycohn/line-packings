module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.box27924_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.box27924_7_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.box27924_7_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.box27924_7_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.box27924_7_gram54

/-! # Gram checks for row 27924 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_7_gram18 : Tree 12 := .split 1 0x8271 3 7 (59749611115153) box27924_7_gram19 box27924_7_gram36
private theorem box27924_7_gram18_checked : box27924_7_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram18_run box27924_7_gram18_left_eq box27924_7_gram18_right_eq box27924_7_gram19_checked box27924_7_gram36_checked

def box27924_7_gram17 : Tree 12 := .split 0 0x0 1 7 (-67530474215448) box27924_7_gram18 box27924_7_gram49
private theorem box27924_7_gram17_checked : box27924_7_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram17_run box27924_7_gram17_left_eq box27924_7_gram17_right_eq box27924_7_gram18_checked box27924_7_gram49_checked

def box27924_7_gram16 : Tree 12 := .split 0 0x0 3 7 (98352620757526) box27924_7_gram17 box27924_7_gram54
private theorem box27924_7_gram16_checked : box27924_7_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram16_run box27924_7_gram16_left_eq box27924_7_gram16_right_eq box27924_7_gram17_checked box27924_7_gram54_checked

def box27924_7_gram0 : Tree 12 := .split 7 0x3210a041502121507398a184b093 1 7 (-113914346958115) box27924_7_gram1 box27924_7_gram16
private theorem box27924_7_gram0_checked : box27924_7_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_start = true :=
  Tree.checkToFrom_split_eq box27924_7_gram0_run box27924_7_gram0_left_eq box27924_7_gram0_right_eq box27924_7_gram1_checked box27924_7_gram16_checked

def box27924_7 : CoherenceTree 12 := .box box27924_7_gram0

theorem box27924_7_checked : box27924_7.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27924_7_gram0)
    box27924_7_start_eq box27924_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
