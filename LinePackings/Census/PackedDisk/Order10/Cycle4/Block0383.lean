module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0383

private def images : List Nat := [
  0x110065219283c40330887aa1330804439509b5c24400651193118047219282c460118e54a2911804645527a4c40098e42a51310026450a93c4e3020b232691180484d8e4acc201213521ed619d00110254e02438045999211006549898bde2440045999274523930ea20046011d04b26b6c5e79a8692004401948732518bd23930ea201402304871a13110064418a93c44019527322953080944ce48c460111063a6b1180474d4c8a4c2011d35220d100ce44984544482014f33251120c08348e9ade79360a2a04048e2b9b8ad3008062a5143ce312006229cc9c4d0101482324f010c28390d9ac041191072e6d010464418e9ac482018a33a51644041194874e0e1200651193201429450d79c047326989c6b2380612a086ce6e12006511918204a0198474cce0104862a33128043418e4ce33534402a0ce008c88364f2ae203099343965818405208c93d441010f3426d798405208c944c040a5053da56ccce009245404071a33625653010284d4f6958030a0e44965898022310a93c06849ae415636c0ce0092454a0d3380249152228023310e9440e231423c512130043216e84812231423bd1023806129a8849839ae0e2a0c06be51509240180c2393038d72788c0834899ade79b60a2a04001848511f164c04129068be4d138062218a84cc80088e5325123006129c884e02301cd2266b4184053c8c9450f12806612130204a01984745ed34002491520088a63a279a40d338024915013806229898cc022299279e29338041218a84dd23300249150838cc009245484a010ce4b25072e516192400980309d34416584dcc32080129023020d23a6b301028395269404129067ca0d808c072c8c9a5c60088c42a51019d06111258c060088c42a0f030041194874402301c82320b000c273110596061010d22a4f000c26450e59404309d3441ab6c0480194474d1012806611d350880730d09a5b133802491526480411948744ce0088c42a5112006231cb9c5cc01046522138b0041194874c4a010c863a1312006229cc945422019133a6948e4f830ea201238be4c3a88058e29938ec200041290664a0f740480194464c04309cc4426b120043394c944043099143a6b,
  0x4540466a1d29b0808bccb48cc81020d22a4f310025450d9bcca1026d2262f310025310f94620228466a1d2689100194474c0e30a7143565030c29450e59446011d36452b100ce22a6c4c4c01208c929f130804549317b642544064918e7199100924548c201110549ed11006731699c444019925a62f8b923930ea200403308a8a5f3308045412f9b5a254c06491d03100264d4f8a446011d06266b6008a119e884cc01208c82a4f1008c3392b9c1ec2027132d23030808bccb48e4c2022f32d230008a119a8744460118e4c66b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0xa02af0611380aa56420f1603887913a5b60c22744b394860d7f11452e0c228c40f87081f0d0f0fb4184a003a3fb06a8ec083c6a1836002c3fe055a7606113012684820f1c8388760391520c2264154ac0220d903918c04064c061170000d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x37cada7ba3d8f0ce812463f3bde9675bb94df2bc17a8ca1c9ac4183588bb4651768c82c4af05895dce77729c6e9337caee5ea3202ad3297ace71ca5f8126994d97679ae5510c25f85db39cd12a899812032d29a526384c776298eec330bebc5eb344726b30612f90c25f05da310bb463860d612ed17c5da2f06b8cc0cb1982de7b45895b8b12b695e2ef2a66aa32c6040609006a8f6290c7e5167406b8c093a94e20c0a23951d48d7571060361ca0240723204b4a790600d20bf8c4c634494c871258e220c0923951d08d75410601c2203644406c4880da055a7420c74e2c521c24d2510aea520c65e0722a87cd0f8f1e331629103b14f07281981c8c71b2dae35c6fc658cd0c72fd17620403082058a3f0ab0f0),
      (71, 0x95bc008301f0e50091c97421836104b39610601320bf9c392e7c2c453a4ac7c473e28827cc104fa905880139ddb841807c72803a41e2c365d8c418cf4728128e4bb013a5b89077c8306be09672720c42c41840120d49a39f0a413e4e8d259514d2598eea920c6f84406d91018f22031d22036a440a55101a68e50261d8a76872610725d8860d7d1d88b441845c725d78588a0423f20827cec2c3fc0e502427529a5ea3107297c9faec52f517c393584306b3176cd1403ebc496384bd4638e52f83f5d865ea2f0df2b71f22ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0xe4ba00b115092b1f51cf8aa09f31413eac162009577729060251ca010392eb02c450aa6593473e16827ca104f9e8587f953dd74418e2c728108e4ba45290faa3a58898c6812990c2531ea161f71414b990604d1ca8e64cbb0c830188e50112631904a64193edc31063e11628f89cbaf5351fea20320220374880d388814ca2031f2203724406e08814ea600e61c975a1622892d3ae209f410b0ff439408858a3e8ec537)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 8 190 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0xe941eae227d80c8d8748b5571136c0649586acab0192a570fea1d3ad03a4088748b70f10f4bf4d157e9a48787d90e90261d28603c43e2fd3555ea0fcba14983a75d8a0af50e9d6a1d28456c9ff874a1057113cb8a11c3a45b2b889a5c5040b63d74b12b7ab87f45a9d001d204824281010eb80e943204285166063acc0d5581afcae1fed5a462998078)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 3, 1, 0, 3, 1] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x31030e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x7011ece023c19c6bf338d7d671b00ce35edc8432b39086672108ce4229d67e5b808f17417c4d570fd9ce2bb9d8f87210c2d535edc43303788f66f11ead62195aa6c0354d7d7011dee023b9bc478b788f0640ff6de23b9bc477b746606db1f0d83f2dac430b55c5767387ed54229aa84234824364139ad068bd9ce23b35a2f658486cb0351904e8318543)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x789afcef1fede25f13c508677939aef2741da2a1b480d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (92, 0x671b04ce36059c6c1b38e58671cb2ce39599c72bb39076871fe72920c99c6bd3e486b901a74ce396a5a72533907d951d4ace67564cbadc5581a6733a8ce712a1c7fc4a48519131f7265c8e4ab7b3399d691319ef921aa40570c7928f8e10250e2e561c7fd3788fc6f11f2de23e9bc47c3788f76f11f71a23a6344743588696b10ccd6219dac4344605f36733a3165bde2ac0dc5581989d1ecce67421a446c38b97871726ce70e222d99438ffc871feb0d1fa1bc47f3788fd841093082122163fa378900841096de23fe1042541b17a8362f6fc006dac4384107dc816296fa1f89f24493788f2808c73011809ea080bcc0107f0276fc0285f44cfbe48917c911ef768c5ea111bcc08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 3, 1, 0, 3, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x12e01e25c0534f07959d8c7f155b3a2ab66c56ea79c2d9d372e466e7f94d063f998f2b3004566008b4c01249700ed2e01ddf24484b80a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 3, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2083d95006c084109b0821328031a4f87b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 3, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 3, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 1, 3, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 3, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 1, 3, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 1, 3, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 3, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 3, 1, 0, 3, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 3, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0383
