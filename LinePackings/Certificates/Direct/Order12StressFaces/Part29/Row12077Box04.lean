module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.box12077_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.box12077_4_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.box12077_4_gram50

/-! # Gram checks for row 12077 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_4_gram14 : Tree 12 := .split 0 0x0 10 11 (-111770001300544) box12077_4_gram15 box12077_4_gram50
private theorem box12077_4_gram14_checked : box12077_4_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram14_run box12077_4_gram14_left_eq box12077_4_gram14_right_eq box12077_4_gram15_checked box12077_4_gram50_checked

def box12077_4_gram0 : Tree 12 := .split 14 0x6130213060323260603293b853b8b59842968295b083726365924031 8 10 (-111770001300544) box12077_4_gram1 box12077_4_gram14
private theorem box12077_4_gram0_checked : box12077_4_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_start = true :=
  Tree.checkToFrom_split_eq box12077_4_gram0_run box12077_4_gram0_left_eq box12077_4_gram0_right_eq box12077_4_gram1_checked box12077_4_gram14_checked

def box12077_4 : CoherenceTree 12 := .box box12077_4_gram0

theorem box12077_4_checked : box12077_4.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12077_4_gram0)
    box12077_4_start_eq box12077_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
