module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.box5674_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.box5674_4_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.box5674_4_gram58

/-! # Gram checks for row 5674 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_4_gram1 : Tree 12 := .split 18 0x53203210b2635062603272302130321032612130321032612130321074a9326121303210 1 9 (105646123918880) box5674_4_gram2 box5674_4_gram55
private theorem box5674_4_gram1_checked : box5674_4_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram1_run box5674_4_gram1_left_eq box5674_4_gram1_right_eq box5674_4_gram2_checked box5674_4_gram55_checked

def box5674_4_gram0 : Tree 12 := .split 20 0x2130321032612130321032612130321032612130321032612130321072a5a295b163326121303210 7 9 (-111770001300544) box5674_4_gram1 box5674_4_gram58
private theorem box5674_4_gram0_checked : box5674_4_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_start = true :=
  Tree.checkToFrom_split_eq box5674_4_gram0_run box5674_4_gram0_left_eq box5674_4_gram0_right_eq box5674_4_gram1_checked box5674_4_gram58_checked

def box5674_4 : CoherenceTree 12 := .box box5674_4_gram0

theorem box5674_4_checked : box5674_4.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5674_4_gram0)
    box5674_4_start_eq box5674_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
