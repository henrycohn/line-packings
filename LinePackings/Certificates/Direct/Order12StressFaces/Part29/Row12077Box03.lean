module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.box12077_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.box12077_3_gram14

/-! # Gram checks for row 12077 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_3_gram0 : Tree 12 := .split 15 0x6130213090626032326093b853b8b59842968295b0837263659260324031 8 10 (-111046945961444) box12077_3_gram1 box12077_3_gram14
private theorem box12077_3_gram0_checked : box12077_3_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_start = true :=
  Tree.checkToFrom_split_eq box12077_3_gram0_run box12077_3_gram0_left_eq box12077_3_gram0_right_eq box12077_3_gram1_checked box12077_3_gram14_checked

def box12077_3 : CoherenceTree 12 := .box box12077_3_gram0

theorem box12077_3_checked : box12077_3.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12077_3_gram0)
    box12077_3_start_eq box12077_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
