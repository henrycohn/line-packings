module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0049

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (19, 0x51012130d572620e837564d81d4022461f210184c2391582e60b310100a130d3726200940288c1491579e31312011426229389de14e403e4d81d4022460190aba4d81d4022461f222014c1491579e3132dac1ed91d4022461fa2ac1ed91d4022461fa3ac1ed91d4022461fa4acded81d4022461f962014c1491579e31331855ed91d4022461f9f855ed91d4022461fa09d5ed81d4022461f949d5ed81d4022461f95ac1ed91d4022461fa1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 1 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x83ead91d4022461f9d00082519919a5d00eb008c4621d3aae10be0ac1ed91d4022461f9e000020208f51da910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0xac9cd81d4022461f25ac9cd81d4022461f267d20d91d4022461fab851cd91d4022461f31a49cd81d4022461f24049cd81d402246018793e0da1d4022461fafabe0d91d4022461faa010c262151a3e41b7a010c262151a3e4126b01046539958a6712032014c138d582661509ac9cd81d4022461f28000041291169df911d01046532557a630b891208091a0daadc15a81208091a0daadc154f0110251991a4dd15b000046231537a630039010c25224fab600bb401046532557a630b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (8, 0x93aad81d4022461f27038c26209155241b2f008cc249557a630ac593aad81d4022461f2911006431d59ae20a86010464315583e50a7b010c26214f95600b9240804329d3ab610cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x3080e22151a3644bc201844431cb9c680b6d01002329898be400c60104a41a0dacdc2f8220142432878cdd167900000209477b50910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x20142351898be412a901142432878cdd166200082329898be402e420142432878cdd346620142432878cdd168a00082431478cdd032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (17, 0x200c2431cb9c68592f6100a138d58266625530082539899d615986100866214f95602875200467290d8565286eac24e68907510126c100082431478cdd00f8008c4539899d610be802882351898be42d8f6008ea09478c9065d9008c4621cb9d6128486100e328524469624e01142432878cdd344e0090451a0dacdc2ee5018445390d84e828593080e6209155241b3011008830cb75242edf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x2400cb7308910f0000c599c54081911300000309056bd5910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (30, 0x12010911477d192f8f12808911878d1d848901882431cb9c68592b201ca140cd926a788e2018a138d582666254010c2539899d615b030104c921477d602ecf30202538896565719e008867290d8565285b0104c921477d602edf0104a619c99d614b91010ce60951a4905f1c0104a919898d1d285b0104a919898d1d286e01142351898be42cf61008a438cd84e8848300940349057c59073b3005072889652470f701182451478cdd32d4008c45390d84e8285610088830cb75242ecf049cc59a054081088301142331c99c684d5c201cc5185444a0633d8180e909056d15719fa41cc59a4540818ea22014c708d58491639001844621cb9d6158f901046729898d645a778180e909056d15719e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (13, 0x20142351898be4127120142351898be42d1001182451478cdd159220182451478cdd32e300048800cb7308918720142351898be412520104a619c99d613f6d0104a619c99d615f9e00082329898be400bda41cc59a4540818ea100002411477c59914d20142331c99c6816790104a619c99d612f82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x10466214f95602aa00104851991a4dd2aa0010466214f95600fac0004a400cd838891a200004608cb7411914d0104851991a4dd0fac00002311898bd4914d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (45, 0x1142452477c59123301142452477c59110b01142452477c5912523080871191a494280d1180c7111584950b590100a608d3741102da100c4431cb9c680b5930810711899d142fc550082432878cdd642c30808811cb9d188394118104114fa4d9600550082432878cdd452a3080ea11898c94285650082432878cdd6390118088114f951958f91180e8110d951511cb1180e8110d95150be83080ea11898c94285950082432878cdd644550082432878cdd45811100a9190d851c5a7712900352457c5977bc01142351898be411d642854900cd83888a1761014708cb849132dc00082431478cdd0182008c4539899d6111cb61014708cb849132e3100ca941056d5c70f761014708cb849132d40100c708cb849104800100c708cb8491032d100c893a055d581b3030810711899d14400050082432878cdd63e81180851191a4dd8762118104114fa4d940001100a41a0dacdc5f9e1100a41a0dacdc3f6d0008242a477c5900bd008c4532898cdd0b5911008819cb9d180fac008c4532898cdd0b6d3004e822456d154bc20008242a477c5900c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (15, 0x118253a899c0d65d951014608d374112d8f2004c32213abd52edf3080871191a49428481180c7111584950b6d0100a608d3741102e4008c823993aae11b300308e32852446962553100c709158495592f9c6834bd80228f26c151014608d3741112a90100a608d3741100c61180e41155945928593080e61151a4900be81100a419d3a458286e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (13, 0x120068114f95192ee50104851991a4dd28752280ca090f940c34662280ca090f940c344e2018a138d58266624e008868290f95192f82010ce60951a49059865100ca090f940c16625100ca090f940c168a0100c5090f940c00f8100c85389365614bc25100ca090f940c16790100c5090f940c032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x250089638d910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (38, 0x50980351058cdd7cb85305470089848d8d8e0188243a0bacd8717e201ca140cd926a788c2018a138d5826662512018a138d5826662560104ea29878c90848330202538896565719f008868290f95194b9120182438cb84e865d9010ce60951a490717e2018e3285244696256010cca094f9410592b010cca094f9410592f01142351898be42ccf6285470089848d7cb80285260089740d074012900251878be48a1701182451478cdd32dc008c45410d955c2fc500904640cb75652f8f0285260089740d073b01142331c99c684dca201cc5185444a0633e12980351058cdd8d8e0188243a0bacd88f7f2014c708d58491642c008c46214f956083942014c708d58491644500944720cd8565848920142351898be4123320142331c99c68458120142331c99c68644500082331c99c540182a3a0c2180a12248ea20004a60089740d91a220142331c99c68168a20142331c99c683466)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x11d03285444d9788c62840251c79c508d8e201945090f940c32dc5091460093740d8a1701a0e20953a350719f03082351c99c541592)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 7 126 w = true :=
  ⟨unpackHints 4 16 72 [
      (68, 0x2300aa3a634c0d62562300aa3a634c0d6251010c2539899d61717e2380a642a34c8d788c50994400cf94088d8e53040251c79c507cb82014c708d584914d842014c708d584914dca20154608d374112ccf0188243a0bacd85f1c2014c708d58491452a2014c708d5849145812300aa3a634c0d624e2014c708d58491344e2014c708d5849134661010671191a4942ee50188243a0bacd85b032300aa3a634c0d6254010c2532898cdd592b2380a642a34c8d788e10148311d3a45884891011031193a3d42f8f008867220dac952aa0008867220dac9528750188243a0bacd859862300aa3a634c0d6255010c2532898cdd592f50994400cf94087cb820154608d3741112332014c708d58491168a0104a63a899c0d84832018e30915945565d96100e9aa878a046251200ce60951a4908f7f0118e32852446962516100e9aa878a046254752060309348d78ea26100e9aa878a0462556100e9aa878a0462563008e8090d9515717e3008e8090d95155b033008e8090d9515598640954900cd838877d401142331c99c684d8460094708cb84911d4371010aa9879a04788c00952400cd8388074001844641cbac91600560094708cb8491159271010aa9879a04788e0008c708cb849101820008c708cb849100f8100c88114f9519284810088819cb9d18287530050711899d14600501142331c99c68452a01142331c99c68642c100c851191a4dd8394100d04114fa4d92fc53008e8090d95155f1c1008a41a0dacdc4b9102840249878bd0073b100c88114f9519280d10088819cb9d182aa000904619cb9d612ee5008c45220dacdc28486100e9aa878a04624e01142331c99c68344e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0049
