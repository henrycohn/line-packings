module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram271
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram282
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram349
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram391
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.box19941_24_gram424

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_24_gram50 : Tree 12 := .split 1 0xb051 4 11 (49315370295797) box19941_24_gram51 box19941_24_gram62
private theorem box19941_24_gram50_checked : box19941_24_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram50_run box19941_24_gram50_left_eq box19941_24_gram50_right_eq box19941_24_gram51_checked box19941_24_gram62_checked

def box19941_24_gram80 : Tree 12 := .split 0 0x0 3 11 (-128860601135486) box19941_24_gram81 box19941_24_gram106
private theorem box19941_24_gram80_checked : box19941_24_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram79_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram80_run box19941_24_gram80_left_eq box19941_24_gram80_right_eq box19941_24_gram81_checked box19941_24_gram106_checked

def box19941_24_gram79 : Tree 12 := .split 0 0x0 4 11 (49315370295797) box19941_24_gram80 box19941_24_gram117
private theorem box19941_24_gram79_checked : box19941_24_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram79_run box19941_24_gram79_left_eq box19941_24_gram79_right_eq box19941_24_gram80_checked box19941_24_gram117_checked

def box19941_24_gram49 : Tree 12 := .split 0 0x0 1 11 (49315370295797) box19941_24_gram50 box19941_24_gram79
private theorem box19941_24_gram49_checked : box19941_24_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram49_run box19941_24_gram49_left_eq box19941_24_gram49_right_eq box19941_24_gram50_checked box19941_24_gram79_checked

def box19941_24_gram13 : Tree 12 := .split 0 0x0 3 11 (-140224205541156) box19941_24_gram14 box19941_24_gram49
private theorem box19941_24_gram13_checked : box19941_24_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram13_run box19941_24_gram13_left_eq box19941_24_gram13_right_eq box19941_24_gram14_checked box19941_24_gram49_checked

def box19941_24_gram12 : Tree 12 := .split 0 0x0 4 11 (72042579107136) box19941_24_gram13 box19941_24_gram142
private theorem box19941_24_gram12_checked : box19941_24_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram12_run box19941_24_gram12_left_eq box19941_24_gram12_right_eq box19941_24_gram13_checked box19941_24_gram142_checked

def box19941_24_gram4 : Tree 12 := .split 0 0x0 3 11 (-162951414352495) box19941_24_gram5 box19941_24_gram12
private theorem box19941_24_gram4_checked : box19941_24_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram4_run box19941_24_gram4_left_eq box19941_24_gram4_right_eq box19941_24_gram5_checked box19941_24_gram12_checked

def box19941_24_gram169 : Tree 12 := .split 0 0x0 4 11 (72042579107136) box19941_24_gram170 box19941_24_gram195
private theorem box19941_24_gram169_checked : box19941_24_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram169_run box19941_24_gram169_left_eq box19941_24_gram169_right_eq box19941_24_gram170_checked box19941_24_gram195_checked

def box19941_24_gram3 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram4 box19941_24_gram169
private theorem box19941_24_gram3_checked : box19941_24_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram3_run box19941_24_gram3_left_eq box19941_24_gram3_right_eq box19941_24_gram4_checked box19941_24_gram169_checked

def box19941_24_gram2 : Tree 12 := .split 1 0x93b8 4 11 (117496996729815) box19941_24_gram3 box19941_24_gram204
private theorem box19941_24_gram2_checked : box19941_24_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram2_run box19941_24_gram2_left_eq box19941_24_gram2_right_eq box19941_24_gram3_checked box19941_24_gram204_checked

def box19941_24_gram270 : Tree 12 := .split 0 0x0 4 11 (49315370295797) box19941_24_gram271 box19941_24_gram282
private theorem box19941_24_gram270_checked : box19941_24_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram270_run box19941_24_gram270_left_eq box19941_24_gram270_right_eq box19941_24_gram271_checked box19941_24_gram282_checked

def box19941_24_gram269 : Tree 12 := .split 1 0xb251 3 11 (-94769787918477) box19941_24_gram270 box19941_24_gram311
private theorem box19941_24_gram269_checked : box19941_24_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram269_run box19941_24_gram269_left_eq box19941_24_gram269_right_eq box19941_24_gram270_checked box19941_24_gram311_checked

def box19941_24_gram268 : Tree 12 := .split 0 0x0 1 11 (94769787918475) box19941_24_gram269 box19941_24_gram312
private theorem box19941_24_gram268_checked : box19941_24_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram268_run box19941_24_gram268_left_eq box19941_24_gram268_right_eq box19941_24_gram269_checked box19941_24_gram312_checked

def box19941_24_gram267 : Tree 12 := .split 0 0x0 4 11 (72042579107136) box19941_24_gram268 box19941_24_gram327
private theorem box19941_24_gram267_checked : box19941_24_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram223_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram267_run box19941_24_gram267_left_eq box19941_24_gram267_right_eq box19941_24_gram268_checked box19941_24_gram327_checked

def box19941_24_gram223 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram224 box19941_24_gram267
private theorem box19941_24_gram223_checked : box19941_24_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram223_run box19941_24_gram223_left_eq box19941_24_gram223_right_eq box19941_24_gram224_checked box19941_24_gram267_checked

def box19941_24_gram222 : Tree 12 := .split 0 0x0 3 11 (-72042579107137) box19941_24_gram223 box19941_24_gram346
private theorem box19941_24_gram222_checked : box19941_24_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram221_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram222_run box19941_24_gram222_left_eq box19941_24_gram222_right_eq box19941_24_gram223_checked box19941_24_gram346_checked

def box19941_24_gram221 : Tree 12 := .split 1 0xb083 4 11 (117496996729815) box19941_24_gram222 box19941_24_gram349
private theorem box19941_24_gram221_checked : box19941_24_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram221_run box19941_24_gram221_left_eq box19941_24_gram221_right_eq box19941_24_gram222_checked box19941_24_gram349_checked

def box19941_24_gram1 : Tree 12 := .split 26 0x65716320612042103210615321536052753260325021823021303210215321303210215321303210215321303210215321303210 3 11 (-117496996729816) box19941_24_gram2 box19941_24_gram221
private theorem box19941_24_gram1_checked : box19941_24_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram1_run box19941_24_gram1_left_eq box19941_24_gram1_right_eq box19941_24_gram2_checked box19941_24_gram221_checked

def box19941_24_gram390 : Tree 12 := .split 15 0x65716032b251213061204210321072536153215360526032502121303210 4 11 (117496996729815) box19941_24_gram391 box19941_24_gram424
private theorem box19941_24_gram390_checked : box19941_24_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram390_run box19941_24_gram390_left_eq box19941_24_gram390_right_eq box19941_24_gram391_checked box19941_24_gram424_checked

def box19941_24_gram0 : Tree 12 := .split 23 0x21532130321021532130321021532130321021532130321021532130321021532130321021534371325175312130 1 11 (117496996729815) box19941_24_gram1 box19941_24_gram390
private theorem box19941_24_gram0_checked : box19941_24_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_start = true :=
  Tree.checkToFrom_split_eq box19941_24_gram0_run box19941_24_gram0_left_eq box19941_24_gram0_right_eq box19941_24_gram1_checked box19941_24_gram390_checked

def box19941_24 : CoherenceTree 12 := .box box19941_24_gram0

theorem box19941_24_checked : box19941_24.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208221114021707, 208405831975173) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208405831975173)) (t := box19941_24_gram0)
    box19941_24_start_eq box19941_24_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
