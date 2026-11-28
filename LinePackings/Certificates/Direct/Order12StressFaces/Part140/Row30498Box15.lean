module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram165
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram240
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram249
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram260
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram271
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.box30498_15_gram272

/-! # Gram checks for row 30498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_15_gram23 : Tree 12 := .split 2 0xb762b2a5 2 10 (-83293727974209) box30498_15_gram24 box30498_15_gram31
private theorem box30498_15_gram23_checked : box30498_15_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram23_run box30498_15_gram23_left_eq box30498_15_gram23_right_eq box30498_15_gram24_checked box30498_15_gram31_checked

def box30498_15_gram15 : Tree 12 := .split 4 0x65a070a250a2a072 5 10 (46358218671865) box30498_15_gram16 box30498_15_gram23
private theorem box30498_15_gram15_checked : box30498_15_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram15_run box30498_15_gram15_left_eq box30498_15_gram15_right_eq box30498_15_gram16_checked box30498_15_gram23_checked

def box30498_15_gram5 : Tree 12 := .split 0 0x0 2 10 (-93977199178330) box30498_15_gram6 box30498_15_gram15
private theorem box30498_15_gram5_checked : box30498_15_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram5_run box30498_15_gram5_left_eq box30498_15_gram5_right_eq box30498_15_gram6_checked box30498_15_gram15_checked

def box30498_15_gram47 : Tree 12 := .split 5 0xa38232a0a382a082a072 5 10 (79321912108393) box30498_15_gram48 box30498_15_gram57
private theorem box30498_15_gram47_checked : box30498_15_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram47_run box30498_15_gram47_left_eq box30498_15_gram47_right_eq box30498_15_gram48_checked box30498_15_gram57_checked

def box30498_15_gram103 : Tree 12 := .split 0 0x0 2 10 (-77951992372148) box30498_15_gram104 box30498_15_gram111
private theorem box30498_15_gram103_checked : box30498_15_gram103.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram103_run box30498_15_gram103_left_eq box30498_15_gram103_right_eq box30498_15_gram104_checked box30498_15_gram111_checked

def box30498_15_gram87 : Tree 12 := .split 2 0x42a7a072 5 10 (71080988749261) box30498_15_gram88 box30498_15_gram103
private theorem box30498_15_gram87_checked : box30498_15_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram87_run box30498_15_gram87_left_eq box30498_15_gram87_right_eq box30498_15_gram88_checked box30498_15_gram103_checked

def box30498_15_gram69 : Tree 12 := .split 3 0x876265a775a2 2 10 (-83293727974209) box30498_15_gram70 box30498_15_gram87
private theorem box30498_15_gram69_checked : box30498_15_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram69_run box30498_15_gram69_left_eq box30498_15_gram69_right_eq box30498_15_gram70_checked box30498_15_gram87_checked

def box30498_15_gram133 : Tree 12 := .split 7 0x5471712070a2215065a775a250a2 2 10 (-88635463576270) box30498_15_gram134 box30498_15_gram141
private theorem box30498_15_gram133_checked : box30498_15_gram133.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram133_run box30498_15_gram133_left_eq box30498_15_gram133_right_eq box30498_15_gram134_checked box30498_15_gram141_checked

def box30498_15_gram119 : Tree 12 := .split 3 0x50a8a082a072 5 10 (87562835467525) box30498_15_gram120 box30498_15_gram133
private theorem box30498_15_gram119_checked : box30498_15_gram119.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram119_run box30498_15_gram119_left_eq box30498_15_gram119_right_eq box30498_15_gram120_checked box30498_15_gram133_checked

def box30498_15_gram151 : Tree 12 := .split 0 0x0 2 10 (-77951992372148) box30498_15_gram152 box30498_15_gram165
private theorem box30498_15_gram151_checked : box30498_15_gram151.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram151_run box30498_15_gram151_left_eq box30498_15_gram151_right_eq box30498_15_gram152_checked box30498_15_gram165_checked

def box30498_15_gram177 : Tree 12 := .split 6 0x54717120215070a250a2a072 5 10 (91683297147091) box30498_15_gram178 box30498_15_gram185
private theorem box30498_15_gram177_checked : box30498_15_gram177.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram176_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram177_run box30498_15_gram177_left_eq box30498_15_gram177_right_eq box30498_15_gram178_checked box30498_15_gram185_checked

def box30498_15_gram176 : Tree 12 := .split 0 0x0 2 10 (-77951992372148) box30498_15_gram177 box30498_15_gram192
private theorem box30498_15_gram176_checked : box30498_15_gram176.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram150_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram176_run box30498_15_gram176_left_eq box30498_15_gram176_right_eq box30498_15_gram177_checked box30498_15_gram192_checked

def box30498_15_gram150 : Tree 12 := .split 3 0x65a742a775a2 5 10 (87562835467525) box30498_15_gram151 box30498_15_gram176
private theorem box30498_15_gram150_checked : box30498_15_gram150.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram150_run box30498_15_gram150_left_eq box30498_15_gram150_right_eq box30498_15_gram151_checked box30498_15_gram176_checked

def box30498_15_gram118 : Tree 12 := .split 3 0xb7628762b2a5 2 10 (-83293727974209) box30498_15_gram119 box30498_15_gram150
private theorem box30498_15_gram118_checked : box30498_15_gram118.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram118_run box30498_15_gram118_left_eq box30498_15_gram118_right_eq box30498_15_gram119_checked box30498_15_gram150_checked

def box30498_15_gram68 : Tree 12 := .split 1 0x76a2 5 10 (79321912108393) box30498_15_gram69 box30498_15_gram118
private theorem box30498_15_gram68_checked : box30498_15_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram68_run box30498_15_gram68_left_eq box30498_15_gram68_right_eq box30498_15_gram69_checked box30498_15_gram118_checked

def box30498_15_gram46 : Tree 12 := .split 0 0x0 2 10 (-93977199178330) box30498_15_gram47 box30498_15_gram68
private theorem box30498_15_gram46_checked : box30498_15_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram46_run box30498_15_gram46_left_eq box30498_15_gram46_right_eq box30498_15_gram47_checked box30498_15_gram68_checked

def box30498_15_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (62840065390129) box30498_15_gram5 box30498_15_gram46
private theorem box30498_15_gram4_checked : box30498_15_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram4_run box30498_15_gram4_left_eq box30498_15_gram4_right_eq box30498_15_gram5_checked box30498_15_gram46_checked

def box30498_15_gram3 : Tree 12 := .split 0 0x0 2 10 (-72610256770087) box30498_15_gram4 box30498_15_gram203
private theorem box30498_15_gram3_checked : box30498_15_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram3_run box30498_15_gram3_left_eq box30498_15_gram3_right_eq box30498_15_gram4_checked box30498_15_gram203_checked

def box30498_15_gram224 : Tree 12 := .split 4 0xb76265a7b2a575a2 2 10 (-77951992372148) box30498_15_gram225 box30498_15_gram232
private theorem box30498_15_gram224_checked : box30498_15_gram224.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram223_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram224_run box30498_15_gram224_left_eq box30498_15_gram224_right_eq box30498_15_gram225_checked box30498_15_gram232_checked

def box30498_15_gram239 : Tree 12 := .split 4 0xb862b762b2a582a5 2 10 (-77951992372148) box30498_15_gram240 box30498_15_gram249
private theorem box30498_15_gram239_checked : box30498_15_gram239.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram223_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram239_run box30498_15_gram239_left_eq box30498_15_gram239_right_eq box30498_15_gram240_checked box30498_15_gram249_checked

def box30498_15_gram223 : Tree 12 := .split 2 0x876276a2 5 10 (102976240345429) box30498_15_gram224 box30498_15_gram239
private theorem box30498_15_gram223_checked : box30498_15_gram223.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram209_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram223_run box30498_15_gram223_left_eq box30498_15_gram223_right_eq box30498_15_gram224_checked box30498_15_gram239_checked

def box30498_15_gram209 : Tree 12 := .split 0 0x0 2 10 (-83293727974209) box30498_15_gram210 box30498_15_gram223
private theorem box30498_15_gram209_checked : box30498_15_gram209.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram208_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram209_run box30498_15_gram209_left_eq box30498_15_gram209_right_eq box30498_15_gram210_checked box30498_15_gram223_checked

def box30498_15_gram208 : Tree 12 := .split 0 0x0 5 10 (110148721864201) box30498_15_gram209 box30498_15_gram260
private theorem box30498_15_gram208_checked : box30498_15_gram208.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram206_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram208_run box30498_15_gram208_left_eq box30498_15_gram208_right_eq box30498_15_gram209_checked box30498_15_gram260_checked

def box30498_15_gram206 : Tree 12 := .split 0 0x0 2 10 (-93977199178330) box30498_15_gram207 box30498_15_gram208
private theorem box30498_15_gram206_checked : box30498_15_gram206.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram206_run box30498_15_gram206_left_eq box30498_15_gram206_right_eq box30498_15_gram207_checked box30498_15_gram208_checked

def box30498_15_gram205 : Tree 12 := .split 3 0x70a676a2a082 5 10 (124493684901745) box30498_15_gram206 box30498_15_gram271
private theorem box30498_15_gram205_checked : box30498_15_gram205.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram205_run box30498_15_gram205_left_eq box30498_15_gram205_right_eq box30498_15_gram206_checked box30498_15_gram271_checked

def box30498_15_gram204 : Tree 12 := .split 1 0xb7a5 2 10 (-72610256770087) box30498_15_gram205 box30498_15_gram272
private theorem box30498_15_gram204_checked : box30498_15_gram204.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram204_run box30498_15_gram204_left_eq box30498_15_gram204_right_eq box30498_15_gram205_checked box30498_15_gram272_checked

def box30498_15_gram2 : Tree 12 := .split 1 0xa062 5 10 (95803758826657) box30498_15_gram3 box30498_15_gram204
private theorem box30498_15_gram2_checked : box30498_15_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram2_run box30498_15_gram2_left_eq box30498_15_gram2_right_eq box30498_15_gram3_checked box30498_15_gram204_checked

def box30498_15_gram0 : Tree 12 := .split 3 0x5497a2866082 2 10 (-115344141586572) box30498_15_gram1 box30498_15_gram2
private theorem box30498_15_gram0_checked : box30498_15_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_start = true :=
  Tree.checkToFrom_split_eq box30498_15_gram0_run box30498_15_gram0_left_eq box30498_15_gram0_right_eq box30498_15_gram1_checked box30498_15_gram2_checked

def box30498_15 : CoherenceTree 12 := .box box30498_15_gram0

theorem box30498_15_checked : box30498_15.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30498_15_gram0)
    box30498_15_start_eq box30498_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
