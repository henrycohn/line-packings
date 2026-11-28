module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.box5620_9_gram96

/-! # Gram checks for row 5620 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_9_gram3 : Tree 12 := .split 1 0x9843 7 9 (-161441033371360) box5620_9_gram4 box5620_9_gram33
private theorem box5620_9_gram3_checked : box5620_9_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram3_run box5620_9_gram3_left_eq box5620_9_gram3_right_eq box5620_9_gram4_checked box5620_9_gram33_checked

def box5620_9_gram2 : Tree 12 := .split 0 0x0 3 9 (-128630928968585) box5620_9_gram3 box5620_9_gram58
private theorem box5620_9_gram2_checked : box5620_9_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram2_run box5620_9_gram2_left_eq box5620_9_gram2_right_eq box5620_9_gram3_checked box5620_9_gram58_checked

def box5620_9_gram1 : Tree 12 := .split 19 0x6032321082632130321093629162326121303210326121303210326121303210326121303210 1 9 (107463224817129) box5620_9_gram2 box5620_9_gram59
private theorem box5620_9_gram1_checked : box5620_9_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram1_run box5620_9_gram1_left_eq box5620_9_gram1_right_eq box5620_9_gram2_checked box5620_9_gram59_checked

def box5620_9_gram61 : Tree 12 := .split 0 0x0 3 9 (-128630928968585) box5620_9_gram62 box5620_9_gram95
private theorem box5620_9_gram61_checked : box5620_9_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram61_run box5620_9_gram61_left_eq box5620_9_gram61_right_eq box5620_9_gram62_checked box5620_9_gram95_checked

def box5620_9_gram60 : Tree 12 := .split 17 0x60322130321082632130321032612130321093629162326121303210326121303210 1 9 (107463224817129) box5620_9_gram61 box5620_9_gram96
private theorem box5620_9_gram60_checked : box5620_9_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram60_run box5620_9_gram60_left_eq box5620_9_gram60_right_eq box5620_9_gram61_checked box5620_9_gram96_checked

def box5620_9_gram0 : Tree 12 := .split 10 0x32612130321032612130321072a5a29532612130 7 9 (-115399824534878) box5620_9_gram1 box5620_9_gram60
private theorem box5620_9_gram0_checked : box5620_9_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_start = true :=
  Tree.checkToFrom_split_eq box5620_9_gram0_run box5620_9_gram0_left_eq box5620_9_gram0_right_eq box5620_9_gram1_checked box5620_9_gram60_checked

def box5620_9 : CoherenceTree 12 := .box box5620_9_gram0

theorem box5620_9_checked : box5620_9.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5620_9_gram0)
    box5620_9_start_eq box5620_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
