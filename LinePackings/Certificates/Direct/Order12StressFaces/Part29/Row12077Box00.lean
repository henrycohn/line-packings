module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00.box12077_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00.box12077_0_gram14

/-! # Gram checks for row 12077 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_0_gram0 : Tree 12 := .split 12 0x21306032326053b8b59842968295b0837263659260324031 8 10 (-108883598559678) box12077_0_gram1 box12077_0_gram14
private theorem box12077_0_gram0_checked : box12077_0_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_start = true :=
  Tree.checkToFrom_split_eq box12077_0_gram0_run box12077_0_gram0_left_eq box12077_0_gram0_right_eq box12077_0_gram1_checked box12077_0_gram14_checked

def box12077_0 : CoherenceTree 12 := .box box12077_0_gram0

theorem box12077_0_checked : box12077_0.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12077_0_gram0)
    box12077_0_start_eq box12077_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
