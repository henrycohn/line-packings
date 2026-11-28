module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.box5620_8_gram94

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_8_gram3 : Tree 12 := .split 1 0x9843 7 9 (-160892363325204) box5620_8_gram4 box5620_8_gram33
private theorem box5620_8_gram3_checked : box5620_8_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram3_run box5620_8_gram3_left_eq box5620_8_gram3_right_eq box5620_8_gram4_checked box5620_8_gram33_checked

def box5620_8_gram2 : Tree 12 := .split 0 0x0 3 9 (-128326820666607) box5620_8_gram3 box5620_8_gram58
private theorem box5620_8_gram2_checked : box5620_8_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram2_run box5620_8_gram2_left_eq box5620_8_gram2_right_eq box5620_8_gram3_checked box5620_8_gram58_checked

def box5620_8_gram1 : Tree 12 := .split 18 0x321060322130321093629162326121303210326121303210326121303210326121303210 1 9 (107101279005143) box5620_8_gram2 box5620_8_gram59
private theorem box5620_8_gram1_checked : box5620_8_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram1_run box5620_8_gram1_left_eq box5620_8_gram1_right_eq box5620_8_gram2_checked box5620_8_gram59_checked

def box5620_8_gram61 : Tree 12 := .split 0 0x0 3 9 (-128326820666607) box5620_8_gram62 box5620_8_gram93
private theorem box5620_8_gram61_checked : box5620_8_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram61_run box5620_8_gram61_left_eq box5620_8_gram61_right_eq box5620_8_gram62_checked box5620_8_gram93_checked

def box5620_8_gram60 : Tree 12 := .split 15 0x321093629162213032106032326121303210326121303210326121303210 1 9 (107101279005143) box5620_8_gram61 box5620_8_gram94
private theorem box5620_8_gram60_checked : box5620_8_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram60_run box5620_8_gram60_left_eq box5620_8_gram60_right_eq box5620_8_gram61_checked box5620_8_gram94_checked

def box5620_8_gram0 : Tree 12 := .split 13 0x3261213032102130321032612130321072a5a295326121303210 7 9 (-114671920349500) box5620_8_gram1 box5620_8_gram60
private theorem box5620_8_gram0_checked : box5620_8_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_start = true :=
  Tree.checkToFrom_split_eq box5620_8_gram0_run box5620_8_gram0_left_eq box5620_8_gram0_right_eq box5620_8_gram1_checked box5620_8_gram60_checked

def box5620_8 : CoherenceTree 12 := .box box5620_8_gram0

theorem box5620_8_checked : box5620_8.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5620_8_gram0)
    box5620_8_start_eq box5620_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
