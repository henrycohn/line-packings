module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram202
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram252
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram267
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram274
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram296
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram305
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram337
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.box27679_13_gram366

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_13_gram15 : Tree 12 := .split 0 0x0 1 7 (-62359158420011) box27679_13_gram16 box27679_13_gram37
private theorem box27679_13_gram15_checked : box27679_13_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram15_run box27679_13_gram15_left_eq box27679_13_gram15_right_eq box27679_13_gram16_checked box27679_13_gram37_checked

def box27679_13_gram1 : Tree 12 := .split 4 0x4395549364315431 1 7 (-97036024737693) box27679_13_gram2 box27679_13_gram15
private theorem box27679_13_gram1_checked : box27679_13_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram1_run box27679_13_gram1_left_eq box27679_13_gram1_right_eq box27679_13_gram2_checked box27679_13_gram15_checked

def box27679_13_gram57 : Tree 12 := .split 4 0xb083804375415431 1 7 (-114374457896534) box27679_13_gram58 box27679_13_gram63
private theorem box27679_13_gram57_checked : box27679_13_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram57_run box27679_13_gram57_left_eq box27679_13_gram57_right_eq box27679_13_gram58_checked box27679_13_gram63_checked

def box27679_13_gram77 : Tree 12 := .split 3 0x213032717531 3 4 (155199850510245) box27679_13_gram78 box27679_13_gram83
private theorem box27679_13_gram77_checked : box27679_13_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram77_run box27679_13_gram77_left_eq box27679_13_gram77_right_eq box27679_13_gram78_checked box27679_13_gram83_checked

def box27679_13_gram99 : Tree 12 := .split 0 0x0 3 4 (150446028040032) box27679_13_gram100 box27679_13_gram105
private theorem box27679_13_gram99_checked : box27679_13_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram99_run box27679_13_gram99_left_eq box27679_13_gram99_right_eq box27679_13_gram100_checked box27679_13_gram105_checked

def box27679_13_gram89 : Tree 12 := .split 0 0x0 1 7 (-105705241317114) box27679_13_gram90 box27679_13_gram99
private theorem box27679_13_gram89_checked : box27679_13_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram89_run box27679_13_gram89_left_eq box27679_13_gram89_right_eq box27679_13_gram90_checked box27679_13_gram99_checked

def box27679_13_gram112 : Tree 12 := .split 1 0xb384 1 7 (-105705241317114) box27679_13_gram113 box27679_13_gram124
private theorem box27679_13_gram112_checked : box27679_13_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram112_run box27679_13_gram112_left_eq box27679_13_gram112_right_eq box27679_13_gram113_checked box27679_13_gram124_checked

def box27679_13_gram88 : Tree 12 := .split 0 0x0 3 4 (155199850510245) box27679_13_gram89 box27679_13_gram112
private theorem box27679_13_gram88_checked : box27679_13_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram88_run box27679_13_gram88_left_eq box27679_13_gram88_right_eq box27679_13_gram89_checked box27679_13_gram112_checked

def box27679_13_gram76 : Tree 12 := .split 1 0xb384 1 7 (-114374457896534) box27679_13_gram77 box27679_13_gram88
private theorem box27679_13_gram76_checked : box27679_13_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram76_run box27679_13_gram76_left_eq box27679_13_gram76_right_eq box27679_13_gram77_checked box27679_13_gram88_checked

def box27679_13_gram56 : Tree 12 := .split 0 0x0 3 4 (145692205569820) box27679_13_gram57 box27679_13_gram76
private theorem box27679_13_gram56_checked : box27679_13_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram56_run box27679_13_gram56_left_eq box27679_13_gram56_right_eq box27679_13_gram57_checked box27679_13_gram76_checked

def box27679_13_gram54 : Tree 12 := .split 3 0x914340313210 1 7 (-131712891055375) box27679_13_gram55 box27679_13_gram56
private theorem box27679_13_gram54_checked : box27679_13_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram54_run box27679_13_gram54_left_eq box27679_13_gram54_right_eq box27679_13_gram55_checked box27679_13_gram56_checked

def box27679_13_gram53 : Tree 12 := .split 0 0x0 3 4 (164707495450670) box27679_13_gram54 box27679_13_gram137
private theorem box27679_13_gram53_checked : box27679_13_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram53_run box27679_13_gram53_left_eq box27679_13_gram53_right_eq box27679_13_gram54_checked box27679_13_gram137_checked

def box27679_13_gram155 : Tree 12 := .split 39 0xa387a4535471a490a840a09575a3a973a073a453a490a387a840a095a4535031a4905341a073547175a3a973a097a387a08784717031a897a3978173807350437091987195715471974173417041 3 4 (131430738159182) box27679_13_gram156 box27679_13_gram159
private theorem box27679_13_gram155_checked : box27679_13_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram155_run box27679_13_gram155_left_eq box27679_13_gram155_right_eq box27679_13_gram156_checked box27679_13_gram159_checked

def box27679_13_gram151 : Tree 12 := .split 5 0x91439043754154314031 1 7 (-88366808158273) box27679_13_gram152 box27679_13_gram155
private theorem box27679_13_gram151_checked : box27679_13_gram151.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram150_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram151_run box27679_13_gram151_left_eq box27679_13_gram151_right_eq box27679_13_gram152_checked box27679_13_gram155_checked

def box27679_13_gram163 : Tree 12 := .split 13 0x5471a387a087a897807375639871847197417541734170417031 3 4 (140938383099607) box27679_13_gram164 box27679_13_gram169
private theorem box27679_13_gram163_checked : box27679_13_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram162_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram163_run box27679_13_gram163_left_eq box27679_13_gram163_right_eq box27679_13_gram164_checked box27679_13_gram169_checked

def box27679_13_gram162 : Tree 12 := .split 4 0xb384914373414031 1 7 (-88366808158273) box27679_13_gram163 box27679_13_gram176
private theorem box27679_13_gram162_checked : box27679_13_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram150_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram162_run box27679_13_gram162_left_eq box27679_13_gram162_right_eq box27679_13_gram163_checked box27679_13_gram176_checked

def box27679_13_gram150 : Tree 12 := .split 0 0x0 3 4 (136184560629395) box27679_13_gram151 box27679_13_gram162
private theorem box27679_13_gram150_checked : box27679_13_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram150_run box27679_13_gram150_left_eq box27679_13_gram150_right_eq box27679_13_gram151_checked box27679_13_gram162_checked

def box27679_13_gram193 : Tree 12 := .split 48 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185baa387a89575a3a973b5718571534185baa387a89575a3a973b57185715471534185ba75a3b5715471a387a8b775a3b78198717031a397a3878173957197417341 3 4 (131430738159182) box27679_13_gram194 box27679_13_gram197
private theorem box27679_13_gram193_checked : box27679_13_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram192_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram193_run box27679_13_gram193_left_eq box27679_13_gram193_right_eq box27679_13_gram194_checked box27679_13_gram197_checked

def box27679_13_gram192 : Tree 12 := .split 5 0xb1939843914390434031 1 7 (-71028374999432) box27679_13_gram193 box27679_13_gram202
private theorem box27679_13_gram192_checked : box27679_13_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram191_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram192_run box27679_13_gram192_left_eq box27679_13_gram192_right_eq box27679_13_gram193_checked box27679_13_gram202_checked

def box27679_13_gram207 : Tree 12 := .split 1 0x9143 1 7 (-71028374999432) box27679_13_gram208 box27679_13_gram223
private theorem box27679_13_gram207_checked : box27679_13_gram207.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram191_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram207_run box27679_13_gram207_left_eq box27679_13_gram207_right_eq box27679_13_gram208_checked box27679_13_gram223_checked

def box27679_13_gram191 : Tree 12 := .split 3 0xa8b7b781b741 3 4 (136184560629395) box27679_13_gram192 box27679_13_gram207
private theorem box27679_13_gram191_checked : box27679_13_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram191_run box27679_13_gram191_left_eq box27679_13_gram191_right_eq box27679_13_gram192_checked box27679_13_gram207_checked

def box27679_13_gram149 : Tree 12 := .split 4 0xb193b08391435431 1 7 (-79697591578852) box27679_13_gram150 box27679_13_gram191
private theorem box27679_13_gram149_checked : box27679_13_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram148_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram149_run box27679_13_gram149_left_eq box27679_13_gram149_right_eq box27679_13_gram150_checked box27679_13_gram191_checked

def box27679_13_gram237 : Tree 12 := .split 0 0x0 3 4 (150446028040032) box27679_13_gram238 box27679_13_gram245
private theorem box27679_13_gram237_checked : box27679_13_gram237.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram236_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram237_run box27679_13_gram237_left_eq box27679_13_gram237_right_eq box27679_13_gram238_checked box27679_13_gram245_checked

def box27679_13_gram236 : Tree 12 := .split 0 0x0 1 7 (-88366808158273) box27679_13_gram237 box27679_13_gram252
private theorem box27679_13_gram236_checked : box27679_13_gram236.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram235_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram236_run box27679_13_gram236_left_eq box27679_13_gram236_right_eq box27679_13_gram237_checked box27679_13_gram252_checked

def box27679_13_gram266 : Tree 12 := .split 0 0x0 3 4 (159953672980457) box27679_13_gram267 box27679_13_gram274
private theorem box27679_13_gram266_checked : box27679_13_gram266.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram265_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram266_run box27679_13_gram266_left_eq box27679_13_gram266_right_eq box27679_13_gram267_checked box27679_13_gram274_checked

def box27679_13_gram265 : Tree 12 := .split 1 0x7341 1 7 (-88366808158273) box27679_13_gram266 box27679_13_gram281
private theorem box27679_13_gram265_checked : box27679_13_gram265.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram235_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram265_run box27679_13_gram265_left_eq box27679_13_gram265_right_eq box27679_13_gram266_checked box27679_13_gram281_checked

def box27679_13_gram235 : Tree 12 := .split 0 0x0 3 4 (155199850510245) box27679_13_gram236 box27679_13_gram265
private theorem box27679_13_gram235_checked : box27679_13_gram235.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram234_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram235_run box27679_13_gram235_left_eq box27679_13_gram235_right_eq box27679_13_gram236_checked box27679_13_gram265_checked

def box27679_13_gram295 : Tree 12 := .split 0 0x0 1 7 (-71028374999432) box27679_13_gram296 box27679_13_gram305
private theorem box27679_13_gram295_checked : box27679_13_gram295.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram294_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram295_run box27679_13_gram295_left_eq box27679_13_gram295_right_eq box27679_13_gram296_checked box27679_13_gram305_checked

def box27679_13_gram294 : Tree 12 := .split 2 0xb7417341 3 4 (155199850510245) box27679_13_gram295 box27679_13_gram312
private theorem box27679_13_gram294_checked : box27679_13_gram294.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram234_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram294_run box27679_13_gram294_left_eq box27679_13_gram294_right_eq box27679_13_gram295_checked box27679_13_gram312_checked

def box27679_13_gram234 : Tree 12 := .split 3 0xb384b1939143 1 7 (-79697591578852) box27679_13_gram235 box27679_13_gram294
private theorem box27679_13_gram234_checked : box27679_13_gram234.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram234_run box27679_13_gram234_left_eq box27679_13_gram234_right_eq box27679_13_gram235_checked box27679_13_gram294_checked

def box27679_13_gram148 : Tree 12 := .split 0 0x0 3 4 (145692205569820) box27679_13_gram149 box27679_13_gram234
private theorem box27679_13_gram148_checked : box27679_13_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram147_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram148_run box27679_13_gram148_left_eq box27679_13_gram148_right_eq box27679_13_gram149_checked box27679_13_gram234_checked

def box27679_13_gram331 : Tree 12 := .split 3 0xa091a1875471 3 4 (136184560629395) box27679_13_gram332 box27679_13_gram337
private theorem box27679_13_gram331_checked : box27679_13_gram331.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram330_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram331_run box27679_13_gram331_left_eq box27679_13_gram331_right_eq box27679_13_gram332_checked box27679_13_gram337_checked

def box27679_13_gram330 : Tree 12 := .split 4 0x5493914390434031 1 7 (-45020725261170) box27679_13_gram331 box27679_13_gram348
private theorem box27679_13_gram330_checked : box27679_13_gram330.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram329_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram330_run box27679_13_gram330_left_eq box27679_13_gram330_right_eq box27679_13_gram331_checked box27679_13_gram348_checked

def box27679_13_gram329 : Tree 12 := .split 5 0xa187a8b7a175b781b741 3 4 (145692205569820) box27679_13_gram330 box27679_13_gram351
private theorem box27679_13_gram329_checked : box27679_13_gram329.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram147_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram329_run box27679_13_gram329_left_eq box27679_13_gram329_right_eq box27679_13_gram330_checked box27679_13_gram351_checked

def box27679_13_gram147 : Tree 12 := .split 4 0xb193914091434031 1 7 (-62359158420011) box27679_13_gram148 box27679_13_gram329
private theorem box27679_13_gram147_checked : box27679_13_gram147.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram147_run box27679_13_gram147_left_eq box27679_13_gram147_right_eq box27679_13_gram148_checked box27679_13_gram329_checked

def box27679_13_gram146 : Tree 12 := .split 0 0x0 3 4 (164707495450670) box27679_13_gram147 box27679_13_gram366
private theorem box27679_13_gram146_checked : box27679_13_gram146.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram146_run box27679_13_gram146_left_eq box27679_13_gram146_right_eq box27679_13_gram147_checked box27679_13_gram366_checked

def box27679_13_gram52 : Tree 12 := .split 1 0xb384 1 7 (-97036024737693) box27679_13_gram53 box27679_13_gram146
private theorem box27679_13_gram52_checked : box27679_13_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram52_run box27679_13_gram52_left_eq box27679_13_gram52_right_eq box27679_13_gram53_checked box27679_13_gram146_checked

def box27679_13_gram0 : Tree 12 := .split 7 0xa8b4b18475637163853121303210 3 4 (126676915688970) box27679_13_gram1 box27679_13_gram52
private theorem box27679_13_gram0_checked : box27679_13_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_start = true :=
  Tree.checkToFrom_split_eq box27679_13_gram0_run box27679_13_gram0_left_eq box27679_13_gram0_right_eq box27679_13_gram1_checked box27679_13_gram52_checked

def box27679_13 : CoherenceTree 12 := .box box27679_13_gram0

theorem box27679_13_checked : box27679_13.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27679_13_gram0)
    box27679_13_start_eq box27679_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
