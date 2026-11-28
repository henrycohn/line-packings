module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram19
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram22
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram25
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram31
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram32
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram38
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram44
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram48
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram52
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram58
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram60
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram65
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram68
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram72
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram80
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram83
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram88
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram98
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram113
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram132
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram141
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.box249_gram142

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box249_gram7 : Tree 12 := .split 0 0x0 1 3 (35299051021376) box249_gram8 box249_gram11
private theorem box249_gram7_checked : box249_gram7.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram6_left = true :=
  Tree.checkToFrom_split_eq box249_gram7_run box249_gram7_left_eq box249_gram7_right_eq box249_gram8_checked box249_gram11_checked

def box249_gram6 : Tree 12 := .split 0 0x0 1 3 (40493752465329) box249_gram7 box249_gram14
private theorem box249_gram6_checked : box249_gram6.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram5_left = true :=
  Tree.checkToFrom_split_eq box249_gram6_run box249_gram6_left_eq box249_gram6_right_eq box249_gram7_checked box249_gram14_checked

def box249_gram18 : Tree 12 := .split 32 0x4097b186819532647154918390837082867273816381b871b3718731763175318031b8907590b0a58195715491839083a0537381638187317531731081959183 3 5 (-136525697649831) box249_gram19 box249_gram22
private theorem box249_gram18_checked : box249_gram18.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram17_left = true :=
  Tree.checkToFrom_split_eq box249_gram18_run box249_gram18_left_eq box249_gram18_right_eq box249_gram19_checked box249_gram22_checked

def box249_gram24 : Tree 12 := .split 109 0x908376437143708286727381638176316431803197b08790b186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b891968173816381b8718451a54176316431803197b08790b590b186a186b0a581958095a9859485a8938493918390837643714370828672b89173816381b0718451a54176316431803181959183a9539853a1539153a0538053714373816381b871435187315031 1 3 (37896401743352) box249_gram25 box249_gram28
private theorem box249_gram24_checked : box249_gram24.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram23_left = true :=
  Tree.checkToFrom_split_eq box249_gram24_run box249_gram24_left_eq box249_gram24_right_eq box249_gram25_checked box249_gram28_checked

def box249_gram30 : Tree 12 := .split 326 0xa6b84297b186b0a56394a57492647154708286727062968173816381b871b07176316431603197b0b8908790b5907590a73073104297b186b0a56394a57492647154708286727062968173816381b871b07176316431603197b0b8908790b5907590a730a23073104297b186b0a56394a574926471549283708286727062968173816381b871b07176316431603197b0b8908790b5907590a7307310b186b0a56394a5747154708286727062968173816381b871b071763164318031603197b0b8908790b59075903280a7304297b186b0a5819594856394a5747154a893928391839083a94370828672968173816381b871b071763184316431803197b0b8908790b59075903280a730b186b0a5819594856394a574926471549183908370828672968173816381b871b071763184316431803197b0b8908790b5907590a730b186b0a5819594856394a57471549183908370828672968173816381b871b071763184316431803197b0b8908790b5907590a730b186b0a5819594856394a57471549183908370828672968173816381b871b071763184316431803197b0b8908790b5907590a730b186b0a5819594856394a57471549183908370828672b891968173816381b871b0718731763184316431803197b0b5907590a7304297b186b0a5819594856394a574926471549183908370828672b891968173816381b871b0718731763184316431803197b0b5907590a7304297b186b0a5819594856394a5747154928391839083a05370828672b891968173816381b871b071504187317631843164318031403197b0b5907590a730b186b0a5819594856394a5747154849391839083a05370828672b891968173816381b87143518731763175316431b03180315031b590a7307310 2 11 (140473907586338) box249_gram31 box249_gram32
private theorem box249_gram30_checked : box249_gram30.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram29_left = true :=
  Tree.checkToFrom_split_eq box249_gram30_run box249_gram30_left_eq box249_gram30_right_eq box249_gram31_checked box249_gram32_checked

def box249_gram29 : Tree 12 := .split 167 0xb1866394a964715470828672b8919681b38173816381b871b071763187907590b1866394715470828672b891968173816381b871763197b087907590b186948563947154918370828672b891968173816381b871b0718451763197b087907590b1867154908370828672b89173816381b871b07176316431803197b087907590b18681959485639471549183908370828672b891968173816381b871b071845176316431803197b087907590b18681959485639471549183908370828672b89196816381b871b07184517631803197b087907590b1868195948570828672b8916381b871b071763197b08790b186715491839083764370828672b89173816381b071845176316431b031803187907590b18681958095a9857154a89391839083764370828672b89173816381b87180318790759081958095a985a89391839083a953985391538053764373815031 1 3 (37896401743352) box249_gram30 box249_gram33
private theorem box249_gram29_checked : box249_gram29.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram23_right = true :=
  Tree.checkToFrom_split_eq box249_gram29_run box249_gram29_left_eq box249_gram29_right_eq box249_gram30_checked box249_gram33_checked

def box249_gram23 : Tree 12 := .split 11 0x60949083643180318195948591838431403163814351 3 5 (-136525697649831) box249_gram24 box249_gram29
private theorem box249_gram23_checked : box249_gram23.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram17_right = true :=
  Tree.checkToFrom_split_eq box249_gram23_run box249_gram23_left_eq box249_gram23_right_eq box249_gram24_checked box249_gram29_checked

def box249_gram17 : Tree 12 := .split 4 0x8053809598535041 1 3 (35299051021376) box249_gram18 box249_gram23
private theorem box249_gram17_checked : box249_gram17.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram16_left = true :=
  Tree.checkToFrom_split_eq box249_gram17_run box249_gram17_left_eq box249_gram17_right_eq box249_gram18_checked box249_gram23_checked

def box249_gram36 : Tree 12 := .split 194 0x4097b186819580959485715421549083a95370828672b891738163818451504187317631753197b07590917042974097b186819580959485a57471549283908370828672b89173816381b0718451504187317631753197b0759091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b0759091704097b18681958095948571549183908370828672b89173816381b0718451504187317631753197b0759091704097b18681958095948571549183908370828672b89173816381b0718451504187317631753197b0759091704097b1868195809594857154918390837082b89173816381b0718053708286728451504187317631753197b04097b18681959485715470828672b89163817631753197b0759091709183908380537082867273816381b0715041873176318431b031a9504097b18681958095918390838053867273816381504187317631403181958095a98594857154b8938493918398536381b371435150417531 1 3 (35299051021376) box249_gram37 box249_gram38
private theorem box249_gram36_checked : box249_gram36.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram16_right = true :=
  Tree.checkToFrom_split_eq box249_gram36_run box249_gram36_left_eq box249_gram36_right_eq box249_gram37_checked box249_gram38_checked

def box249_gram16 : Tree 12 := .split 2 0x40317310 3 5 (-133806345076711) box249_gram17 box249_gram36
private theorem box249_gram16_checked : box249_gram16.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram15_left = true :=
  Tree.checkToFrom_split_eq box249_gram16_run box249_gram16_left_eq box249_gram16_right_eq box249_gram17_checked box249_gram36_checked

def box249_gram47 : Tree 12 := .split 76 0xb186948571548672b8916381b0718451763197b0735073107590b186819571549183908370828672b8916381b0717631803197b0879075907350b186819571549183908370828672b8916381b0717631803197b08790759073507310b186b8a581957154918390837082b891638187907590803197b081959183908370826081b07184318031879081958095b0a391839853915391435031 1 3 (45688453909281) box249_gram48 box249_gram51
private theorem box249_gram47_checked : box249_gram47.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram43_right = true :=
  Tree.checkToFrom_split_eq box249_gram47_run box249_gram47_left_eq box249_gram47_right_eq box249_gram48_checked box249_gram51_checked

def box249_gram43 : Tree 12 := .split 5 0x50414031b1a8a1534351 3 5 (-133806345076711) box249_gram44 box249_gram47
private theorem box249_gram43_checked : box249_gram43.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram15_right = true :=
  Tree.checkToFrom_split_eq box249_gram43_run box249_gram43_left_eq box249_gram43_right_eq box249_gram44_checked box249_gram47_checked

def box249_gram15 : Tree 12 := .split 1 0xb893 1 3 (40493752465329) box249_gram16 box249_gram43
private theorem box249_gram15_checked : box249_gram15.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram5_right = true :=
  Tree.checkToFrom_split_eq box249_gram15_run box249_gram15_left_eq box249_gram15_right_eq box249_gram16_checked box249_gram43_checked

def box249_gram5 : Tree 12 := .split 0 0x0 3 5 (-139245050222950) box249_gram6 box249_gram15
private theorem box249_gram5_checked : box249_gram5.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram4_left = true :=
  Tree.checkToFrom_split_eq box249_gram5_run box249_gram5_left_eq box249_gram5_right_eq box249_gram6_checked box249_gram15_checked

def box249_gram4 : Tree 12 := .split 4 0x63a5b3a5a0534053 1 3 (50883155353234) box249_gram5 box249_gram52
private theorem box249_gram4_checked : box249_gram4.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram3_left = true :=
  Tree.checkToFrom_split_eq box249_gram4_run box249_gram4_left_eq box249_gram4_right_eq box249_gram5_checked box249_gram52_checked

def box249_gram59 : Tree 12 := .split 18 0x715486726381b37194517631759091707154908370828672738163818731763175318031 3 5 (-121278993354324) box249_gram60 box249_gram65
private theorem box249_gram59_checked : box249_gram59.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram57_right = true :=
  Tree.checkToFrom_split_eq box249_gram59_run box249_gram59_left_eq box249_gram59_right_eq box249_gram60_checked box249_gram65_checked

def box249_gram57 : Tree 12 := .split 33 0x8195715491837082867273816381873176317531819571549183738163818195918375318195715491837531819591838195918387317590b3a590839853a0538053 1 3 (40493752465329) box249_gram58 box249_gram59
private theorem box249_gram57_checked : box249_gram57.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram56_left = true :=
  Tree.checkToFrom_split_eq box249_gram57_run box249_gram57_left_eq box249_gram57_right_eq box249_gram58_checked box249_gram59_checked

def box249_gram56 : Tree 12 := .split 4 0x8095504140317310 3 5 (-114190346778176) box249_gram57 box249_gram68
private theorem box249_gram56_checked : box249_gram56.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram55_left = true :=
  Tree.checkToFrom_split_eq box249_gram56_run box249_gram56_left_eq box249_gram56_right_eq box249_gram57_checked box249_gram68_checked

def box249_gram79 : Tree 12 := .split 21 0x805380959183908380959083809590838095908380959083809590835041403180959853905380534351 1 3 (61272558241139) box249_gram80 box249_gram83
private theorem box249_gram79_checked : box249_gram79.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram71_right = true :=
  Tree.checkToFrom_split_eq box249_gram79_run box249_gram79_left_eq box249_gram79_right_eq box249_gram80_checked box249_gram83_checked

def box249_gram71 : Tree 12 := .split 2 0x50414031 3 5 (-114190346778176) box249_gram72 box249_gram79
private theorem box249_gram71_checked : box249_gram71.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram55_right = true :=
  Tree.checkToFrom_split_eq box249_gram71_run box249_gram71_left_eq box249_gram71_right_eq box249_gram72_checked box249_gram79_checked

def box249_gram55 : Tree 12 := .split 1 0x9853 1 3 (50883155353234) box249_gram56 box249_gram71
private theorem box249_gram55_checked : box249_gram55.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram3_right = true :=
  Tree.checkToFrom_split_eq box249_gram55_run box249_gram55_left_eq box249_gram55_right_eq box249_gram56_checked box249_gram71_checked

def box249_gram3 : Tree 12 := .split 0 0x0 3 5 (-128367639930472) box249_gram4 box249_gram55
private theorem box249_gram3_checked : box249_gram3.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram2_left = true :=
  Tree.checkToFrom_split_eq box249_gram3_run box249_gram3_left_eq box249_gram3_right_eq box249_gram4_checked box249_gram55_checked

def box249_gram2 : Tree 12 := .split 3 0xb3a563a53250 1 3 (71661961129045) box249_gram3 box249_gram88
private theorem box249_gram2_checked : box249_gram2.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram1_left = true :=
  Tree.checkToFrom_split_eq box249_gram2_run box249_gram2_left_eq box249_gram2_right_eq box249_gram3_checked box249_gram88_checked

def box249_gram112 : Tree 12 := .split 1 0x9853 1 3 (92440766904855) box249_gram113 box249_gram132
private theorem box249_gram112_checked : box249_gram112.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram111_left = true :=
  Tree.checkToFrom_split_eq box249_gram112_run box249_gram112_left_eq box249_gram112_right_eq box249_gram113_checked box249_gram132_checked

def box249_gram111 : Tree 12 := .split 4 0x6021213063813281 3 5 (-65058701601652) box249_gram112 box249_gram141
private theorem box249_gram111_checked : box249_gram111.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram97_right = true :=
  Tree.checkToFrom_split_eq box249_gram111_run box249_gram111_left_eq box249_gram111_right_eq box249_gram112_checked box249_gram141_checked

def box249_gram97 : Tree 12 := .split 0 0x0 1 3 (71661961129045) box249_gram98 box249_gram111
private theorem box249_gram97_checked : box249_gram97.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram1_right = true :=
  Tree.checkToFrom_split_eq box249_gram97_run box249_gram97_left_eq box249_gram97_right_eq box249_gram98_checked box249_gram111_checked

def box249_gram1 : Tree 12 := .split 0 0x0 3 5 (-100013053625880) box249_gram2 box249_gram97
private theorem box249_gram1_checked : box249_gram1.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram0_left = true :=
  Tree.checkToFrom_split_eq box249_gram1_run box249_gram1_left_eq box249_gram1_right_eq box249_gram2_checked box249_gram97_checked

def box249_gram0 : Tree 12 := .split 7 0x65a8409784a6a186739475903190 1 3 (113219572680666) box249_gram1 box249_gram142
private theorem box249_gram0_checked : box249_gram0.checkToFrom (encodedSigns sides) (finish box249Bounds) box249Start = true :=
  Tree.checkToFrom_split_eq box249_gram0_run box249_gram0_left_eq box249_gram0_right_eq box249_gram1_checked box249_gram142_checked

def box249 : CoherenceTree 12 := .box box249_gram0

theorem box249_checked : box249.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box249Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box249Start_eq box249_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
