module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08.box12271_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08.box12271_8_gram24

/-! # Gram checks for row 12271 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12271_8_gram0 : Tree 12 := .split 15 0xb28582b5b2852130321082b5b2852130321064b9b3a882b5b285a0832130 0 11 (15525841665142) box12271_8_gram1 box12271_8_gram24
private theorem box12271_8_gram0_checked : box12271_8_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_start = true :=
  Tree.checkToFrom_split_eq box12271_8_gram0_run box12271_8_gram0_left_eq box12271_8_gram0_right_eq box12271_8_gram1_checked box12271_8_gram24_checked

def box12271_8 : CoherenceTree 12 := .box box12271_8_gram0

theorem box12271_8_checked : box12271_8.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12271_8_gram0)
    box12271_8_start_eq box12271_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
