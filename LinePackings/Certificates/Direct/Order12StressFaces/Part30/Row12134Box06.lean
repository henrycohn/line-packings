module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.box12134_6_gram190

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_6_gram43 : Tree 12 := .split 0 0x0 9 10 (113219021286510) box12134_6_gram44 box12134_6_gram69
private theorem box12134_6_gram43_checked : box12134_6_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram43_run box12134_6_gram43_left_eq box12134_6_gram43_right_eq box12134_6_gram44_checked box12134_6_gram69_checked

def box12134_6_gram1 : Tree 12 := .split 1 0xb398 3 10 (-113219021286511) box12134_6_gram2 box12134_6_gram43
private theorem box12134_6_gram1_checked : box12134_6_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram1_run box12134_6_gram1_left_eq box12134_6_gram1_right_eq box12134_6_gram2_checked box12134_6_gram43_checked

def box12134_6_gram132 : Tree 12 := .split 0 0x0 9 10 (113219021286510) box12134_6_gram133 box12134_6_gram190
private theorem box12134_6_gram132_checked : box12134_6_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram100_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram132_run box12134_6_gram132_left_eq box12134_6_gram132_right_eq box12134_6_gram133_checked box12134_6_gram190_checked

def box12134_6_gram100 : Tree 12 := .split 1 0x5398 3 10 (-113219021286511) box12134_6_gram101 box12134_6_gram132
private theorem box12134_6_gram100_checked : box12134_6_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram100_run box12134_6_gram100_left_eq box12134_6_gram100_right_eq box12134_6_gram101_checked box12134_6_gram132_checked

def box12134_6_gram0 : Tree 12 := .split 11 0x32102130321021303210213096b586b592b5b76565b2 3 9 (113219021286510) box12134_6_gram1 box12134_6_gram100
private theorem box12134_6_gram0_checked : box12134_6_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_start = true :=
  Tree.checkToFrom_split_eq box12134_6_gram0_run box12134_6_gram0_left_eq box12134_6_gram0_right_eq box12134_6_gram1_checked box12134_6_gram100_checked

def box12134_6 : CoherenceTree 12 := .box box12134_6_gram0

theorem box12134_6_checked : box12134_6.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12134_6_gram0)
    box12134_6_start_eq box12134_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
