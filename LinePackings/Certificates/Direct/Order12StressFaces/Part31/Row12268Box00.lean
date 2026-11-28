module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.box12268_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00.box12268_0_gram4

/-! # Gram checks for row 12268 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_0_gram0 : Tree 12 := .split 13 0x321021303210213032102130321074b982b5b2a5b37587534031 6 8 (-108883598559678) box12268_0_gram1 box12268_0_gram4
private theorem box12268_0_gram0_checked : box12268_0_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_0_start = true :=
  Tree.checkToFrom_split_eq box12268_0_gram0_run box12268_0_gram0_left_eq box12268_0_gram0_right_eq box12268_0_gram1_checked box12268_0_gram4_checked

def box12268_0 : CoherenceTree 12 := .box box12268_0_gram0

theorem box12268_0_checked : box12268_0.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12268_0_gram0)
    box12268_0_start_eq box12268_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
