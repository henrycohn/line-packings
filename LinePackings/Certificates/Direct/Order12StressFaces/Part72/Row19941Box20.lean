module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram217
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram267
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram301
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.box19941_20_gram334

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_20_gram12 : Tree 12 := .split 1 0xb051 3 11 (-138943994674911) box19941_20_gram13 box19941_20_gram36
private theorem box19941_20_gram12_checked : box19941_20_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram12_run box19941_20_gram12_left_eq box19941_20_gram12_right_eq box19941_20_gram13_checked box19941_20_gram36_checked

def box19941_20_gram77 : Tree 12 := .split 2 0x817387b3 4 11 (47313374026382) box19941_20_gram78 box19941_20_gram91
private theorem box19941_20_gram77_checked : box19941_20_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram55_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram77_run box19941_20_gram77_left_eq box19941_20_gram77_right_eq box19941_20_gram78_checked box19941_20_gram91_checked

def box19941_20_gram55 : Tree 12 := .split 2 0xb652b251 3 11 (-138943994674911) box19941_20_gram56 box19941_20_gram77
private theorem box19941_20_gram55_checked : box19941_20_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram55_run box19941_20_gram55_left_eq box19941_20_gram55_right_eq box19941_20_gram56_checked box19941_20_gram77_checked

def box19941_20_gram11 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram12 box19941_20_gram55
private theorem box19941_20_gram11_checked : box19941_20_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram11_run box19941_20_gram11_left_eq box19941_20_gram11_right_eq box19941_20_gram12_checked box19941_20_gram55_checked

def box19941_20_gram10 : Tree 12 := .split 0 0x0 4 11 (70221029188514) box19941_20_gram11 box19941_20_gram104
private theorem box19941_20_gram10_checked : box19941_20_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram10_run box19941_20_gram10_left_eq box19941_20_gram10_right_eq box19941_20_gram11_checked box19941_20_gram104_checked

def box19941_20_gram4 : Tree 12 := .split 0 0x0 3 11 (-161851649837043) box19941_20_gram5 box19941_20_gram10
private theorem box19941_20_gram4_checked : box19941_20_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram4_run box19941_20_gram4_left_eq box19941_20_gram4_right_eq box19941_20_gram5_checked box19941_20_gram10_checked

def box19941_20_gram129 : Tree 12 := .split 4 0xb652b251b051b731 4 11 (47313374026382) box19941_20_gram130 box19941_20_gram141
private theorem box19941_20_gram129_checked : box19941_20_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram128_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram129_run box19941_20_gram129_left_eq box19941_20_gram129_right_eq box19941_20_gram130_checked box19941_20_gram141_checked

def box19941_20_gram128 : Tree 12 := .split 0 0x0 1 11 (93128684350646) box19941_20_gram129 box19941_20_gram152
private theorem box19941_20_gram128_checked : box19941_20_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram128_run box19941_20_gram128_left_eq box19941_20_gram128_right_eq box19941_20_gram129_checked box19941_20_gram152_checked

def box19941_20_gram127 : Tree 12 := .split 1 0xb731 4 11 (70221029188514) box19941_20_gram128 box19941_20_gram153
private theorem box19941_20_gram127_checked : box19941_20_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram127_run box19941_20_gram127_left_eq box19941_20_gram127_right_eq box19941_20_gram128_checked box19941_20_gram153_checked

def box19941_20_gram3 : Tree 12 := .split 0 0x0 1 11 (70221029188514) box19941_20_gram4 box19941_20_gram127
private theorem box19941_20_gram3_checked : box19941_20_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram3_run box19941_20_gram3_left_eq box19941_20_gram3_right_eq box19941_20_gram4_checked box19941_20_gram127_checked

def box19941_20_gram2 : Tree 12 := .split 0 0x0 4 11 (116036339512778) box19941_20_gram3 box19941_20_gram160
private theorem box19941_20_gram2_checked : box19941_20_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram2_run box19941_20_gram2_left_eq box19941_20_gram2_right_eq box19941_20_gram3_checked box19941_20_gram160_checked

def box19941_20_gram216 : Tree 12 := .split 0 0x0 1 11 (93128684350646) box19941_20_gram217 box19941_20_gram236
private theorem box19941_20_gram216_checked : box19941_20_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram216_run box19941_20_gram216_left_eq box19941_20_gram216_right_eq box19941_20_gram217_checked box19941_20_gram236_checked

def box19941_20_gram215 : Tree 12 := .split 0 0x0 4 11 (70221029188514) box19941_20_gram216 box19941_20_gram251
private theorem box19941_20_gram215_checked : box19941_20_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram215_run box19941_20_gram215_left_eq box19941_20_gram215_right_eq box19941_20_gram216_checked box19941_20_gram251_checked

def box19941_20_gram181 : Tree 12 := .split 0 0x0 1 11 (70221029188514) box19941_20_gram182 box19941_20_gram215
private theorem box19941_20_gram181_checked : box19941_20_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram180_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram181_run box19941_20_gram181_left_eq box19941_20_gram181_right_eq box19941_20_gram182_checked box19941_20_gram215_checked

def box19941_20_gram180 : Tree 12 := .split 0 0x0 3 11 (-70221029188515) box19941_20_gram181 box19941_20_gram266
private theorem box19941_20_gram180_checked : box19941_20_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram179_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram180_run box19941_20_gram180_left_eq box19941_20_gram180_right_eq box19941_20_gram181_checked box19941_20_gram266_checked

def box19941_20_gram179 : Tree 12 := .split 1 0xb083 4 11 (116036339512778) box19941_20_gram180 box19941_20_gram267
private theorem box19941_20_gram179_checked : box19941_20_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram179_run box19941_20_gram179_left_eq box19941_20_gram179_right_eq box19941_20_gram180_checked box19941_20_gram267_checked

def box19941_20_gram1 : Tree 12 := .split 31 0x6571612042107253605275326032502182302130321061532153321021306320321021536052213032102153502121303210215321303210215321303210 3 11 (-116036339512779) box19941_20_gram2 box19941_20_gram179
private theorem box19941_20_gram1_checked : box19941_20_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram1_run box19941_20_gram1_left_eq box19941_20_gram1_right_eq box19941_20_gram2_checked box19941_20_gram179_checked

def box19941_20_gram300 : Tree 12 := .split 31 0x657161207253605275326032b251502121303210615321532130632032102153605250212130421032102153213032102153213032102153b35121303210 4 11 (116036339512778) box19941_20_gram301 box19941_20_gram334
private theorem box19941_20_gram300_checked : box19941_20_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram300_run box19941_20_gram300_left_eq box19941_20_gram300_right_eq box19941_20_gram301_checked box19941_20_gram334_checked

def box19941_20_gram0 : Tree 12 := .split 8 0x21303210215332102153753121303210 1 11 (116036339512778) box19941_20_gram1 box19941_20_gram300
private theorem box19941_20_gram0_checked : box19941_20_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_start = true :=
  Tree.checkToFrom_split_eq box19941_20_gram0_run box19941_20_gram0_left_eq box19941_20_gram0_right_eq box19941_20_gram1_checked box19941_20_gram300_checked

def box19941_20 : CoherenceTree 12 := .box box19941_20_gram0

theorem box19941_20_checked : box19941_20.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (207482242207841, 207666960161307) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207666960161307)) (t := box19941_20_gram0)
    box19941_20_start_eq box19941_20_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
