module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.box12077_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.box12077_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.box12077_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.box12077_15_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.box12077_15_gram100

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_15_gram26 : Tree 12 := .split 0 0x0 8 10 (-72610256770087) box12077_15_gram27 box12077_15_gram58
private theorem box12077_15_gram26_checked : box12077_15_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram26_run box12077_15_gram26_left_eq box12077_15_gram26_right_eq box12077_15_gram27_checked box12077_15_gram58_checked

def box12077_15_gram25 : Tree 12 := .split 0 0x0 10 11 (-164743236225480) box12077_15_gram26 box12077_15_gram77
private theorem box12077_15_gram25_checked : box12077_15_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram25_run box12077_15_gram25_left_eq box12077_15_gram25_right_eq box12077_15_gram26_checked box12077_15_gram77_checked

def box12077_15_gram1 : Tree 12 := .split 0 0x0 8 10 (-115344141586572) box12077_15_gram2 box12077_15_gram25
private theorem box12077_15_gram1_checked : box12077_15_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram1_run box12077_15_gram1_left_eq box12077_15_gram1_right_eq box12077_15_gram2_checked box12077_15_gram25_checked

def box12077_15_gram0 : Tree 12 := .split 16 0x2130603232606032326093b853b8b598b3964296a8958295b2637263b0636592 10 11 (-119787614801521) box12077_15_gram1 box12077_15_gram100
private theorem box12077_15_gram0_checked : box12077_15_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_start = true :=
  Tree.checkToFrom_split_eq box12077_15_gram0_run box12077_15_gram0_left_eq box12077_15_gram0_right_eq box12077_15_gram1_checked box12077_15_gram100_checked

def box12077_15 : CoherenceTree 12 := .box box12077_15_gram0

theorem box12077_15_checked : box12077_15.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12077_15_gram0)
    box12077_15_start_eq box12077_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
