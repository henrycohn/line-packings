module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.box12077_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.box12077_6_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.box12077_6_gram60

/-! # Gram checks for row 12077 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_6_gram16 : Tree 12 := .split 0 0x0 10 11 (-113219021286511) box12077_6_gram17 box12077_6_gram60
private theorem box12077_6_gram16_checked : box12077_6_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram16_run box12077_6_gram16_left_eq box12077_6_gram16_right_eq box12077_6_gram17_checked box12077_6_gram60_checked

def box12077_6_gram0 : Tree 12 := .split 13 0x6130213060323260603293b853b8b598429682957263b0636592 8 10 (-113219021286511) box12077_6_gram1 box12077_6_gram16
private theorem box12077_6_gram0_checked : box12077_6_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_start = true :=
  Tree.checkToFrom_split_eq box12077_6_gram0_run box12077_6_gram0_left_eq box12077_6_gram0_right_eq box12077_6_gram1_checked box12077_6_gram16_checked

def box12077_6 : CoherenceTree 12 := .box box12077_6_gram0

theorem box12077_6_checked : box12077_6.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12077_6_gram0)
    box12077_6_start_eq box12077_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
