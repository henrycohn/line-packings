module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.box27785_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.box27785_0_gram10

/-! # Gram checks for row 27785 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_0_gram0 : Tree 12 := .split 9 0x3210b27676b221303210b276213064b78271 4 8 (-105719409585201) box27785_0_gram1 box27785_0_gram10
private theorem box27785_0_gram0_checked : box27785_0_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_start = true :=
  Tree.checkToFrom_split_eq box27785_0_gram0_run box27785_0_gram0_left_eq box27785_0_gram0_right_eq box27785_0_gram1_checked box27785_0_gram10_checked

def box27785_0 : CoherenceTree 12 := .box box27785_0_gram0

theorem box27785_0_checked : box27785_0.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27785_0_gram0)
    box27785_0_start_eq box27785_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
