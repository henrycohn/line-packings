module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1372

private def images : List Nat := [
  0xb09c60118892a91009c60118892a910088c9d4c95ddd0120067560b2b6f2a3e48102c661151bbe48102866115103e4810286611510104674d8b4c6d412004659513be92ade08102466114f0104885e4d3be8a04a08102866114f95e08102866114fb5608102466114f01046759934c68a05608102466114f001845480f820460104885d4d3be54008045510f3b65000208102466114f946cea30c9510020184822a0c7cad501006121ca6c29365aa2011077aa500115030acf6a255652e2011077aa5033ac40094d822541224e302d1511940118811a135bab71220e302d25119401148119d19b2b701148119d78b27533a640094d822960114e30ad56a2130118811a135bad5121c4019538b2d433a24009576a25412204019935bad401148119d19b2d501148119d78b2931220a20293719961220a20256719940115040ad4619d36009030aefa224bb19c40094d8225411812441aeb55653005661232a29e90185574172bb4a902892a46e919ded69a0810256711541da898b264019cb1da899b96401a0d8808e30af4921ab7009230af1a21ab999c40094d8229668910302d4511d3b42a0120877c94c9d5247580b6c0c230050712b69b12b331c2011138aad4100d4512f34b22f3bed38aaa20118984ae0120877d14c1a6b19b2c60114f75a60230478d14833ac2011498b29264d247580bac0c2a45246580b9b8c2a4d247580b6c0c2755248580b6c8c261013b3930aac6741a0a1029371196332c2011117aa9201a0a1224d2bef412a46011d14b296052e4545871a66ea890e302d251191052e2448cd2ae0e85aa0338834cd8a942e0338834d58a9090e302d151195ac2e0120877c94c8cd246580bab8c271a040094d922969d9c34d560341a59d5c34dd60341a530056712748b12bb99c81025161154a99c810216611527da878aa6201189100c8512d59b22f122460118f8aa9612206011977aa54100d0412f4929edbd2477aa2201189100d251236a312f71013b312aa44e3bd2478b122011cb00952321f4bc4ad859cb9d060231270090e3029251191019c810214611528d9e45500d92046899c4009576a254bd5e45480d820468090e302d451193a5de45480d82046b51e45480d82046bd1e45480d82046018567426d2aea9bd1e8928516100640950302d4611d37c951bd0e023123619c400957822545008811a169baad30056612747aa293004e612b68aa696d60b9d86023927959e8a28516100695a2aa304971006819c810293611563004e61274b2a296008e30af49220b9d9cb8d06023127819c81025661154100ce412f492a0d008ca222169baad11012429ecb5227,
  0x3400812a4f2b6b6018825510f6de50010c24494f8de8c201ccb4d478d1020104c33a8b4c6f20088664dc95d6d0758061220d2ae749228ab30517100685446011ca4b2d385a48a284f61006019c023051ac948020c20114e8b2921220033893bd18a011823390bada12008c4645497de921008853e476d6d0038061220d2ae7444ab0b38cb61002b4046011ca4b29385e48a284f610065080c23a893c6f2940c20110c7aad465a845480f82046128083424d2bef412140230d3ad9d085cc20110c7aa92ac26eb30c95100284aaeb30c951002b426ea30c951002856e89284f610060426ea30c9510022018233913ada0a20142440d59d9cc00900228d28d18eb3a909acc56a04083ad2aacc56a04003a909acc56a0400104a4424d3bef40080822a0f3b6740024e8acc56a0401201033a4b2b6f401882549176d60e2018a95c4fac10600886659d35d60894046011ca4b2d50104a451913cece922b0b38cb6100285846011ca4b2932018aa5c517c906848c20110c7aad4b32845480f82046bc248a284f6100601142440d59d9cc12980238d3ada0800940230d19d1c802250a38cb610020118233913ada0a008c4651517de4800904551919d9c6448460120c5bad5858c20110c7aa92341c023053bd14812900340959d9cc1200a232913bef2922eaa3051710061400822a4f3b6b612140230d49d9d014100228d49d98e019c0230538d1480224aa305171006040c20110c7aa9212200338959d98a942e8a284f6100694288b284f61006141c033093bd14863ac4550119204684846011ca4b2d5032845480f8204604046011ca4b29304248a284f61006989c601188a2ad170a0601188a2ad3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0x1917a205204c05204d19177e05204705204505204905204605204a0e9fe4189f5b05204b05204e05204f052050052058052059189f511514831414bf1414c013147e1714090b9e0005164909a92109a92016a0a90b9e0105164a08e75207292716a0aa1514171414a21414a30c972205164410e6dd13141512232e0c972305164111a4e60b9e0205164609a6230723a709a6220720640c972505164210e6e20b9e0305164708e73f0723a90726260720660b9dff05164b0f66910e94a60da0720c97240516430ad2900b9e040516480ad29503223d0324e4031fcc0697e605164e09a61e0726190697e705164f08e73e07261b0697e805165004c52d0324d2020598020599018596000c4b000c4c000c4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x339ef8349545339ef7321b93314a06314a052fb5552dd0052fb47a2dd082304e2e304e2d2fab222e94c52e94c42dcfde2dd06916a5872dcfd816a2b82dd06429e2df1fe4b616a58810e6b216a2b910e6a42cafa12cafa0072fb2072fb116a01516a0162b59972b599816a5592a5b5616a26b2a5b570723c40723c1281f4729e2e01fe4b716a55a10e6b516a26c10e6a70723c60723c3281f490ad3530ad35116a5570ad35416a26a0ad35203226003225f271ed62635ee16a53c2635f007262f254f5116a53d10e84807263104c59816a53a04c59703250e248c05248c072386932206ad2206ae2206af2125402125412125422125432125442045ea1fe4b816a5431e673a1d60ee1cc5e91cc5e716a5401cc5ea1cc5e81b81781b81791a0177),
      (96, 0x16a54b46d4b63ae0de16a54e3ae0dd0723be072635169ff143481316a54c10e6d945e54516a54f10e7ed0723c0072637169ff2441e5016a5780f66d60e94a516a00643481216a5470ad36b0ad36d16a5490ad36e03225e032512031fdd0e9497371c054238ed0e943d419ca73cc64e3cc64b40b58c3cc63c3cc6373dd42a3dd42940ab490729643f64be38677b3e640a3867cd072faf0729663719ef3867dd0e94b10e94c23cc6243cc62335c8593dd40d07296135c85b3867540729633cc61b3cc61939686410e6903bd3f036d29635cf8b3ae12307263239686336d29435cf8d3867400726340e94be3717510f66de0e94a10ad36a36d28f35c6530ad36c03251016a28f16a28516a28b16a28616a28c16a29016a28816a28916a28e339ef9),
      (24, 0x2dc6f32fb5502dc6eb2dc6f747948e3dd26f16a5753dd26e07296716a00345e54416a57610e7ea07296916a0042dc6d016a5722dc6c74347bf16a57310e6d52cafa3072fb0434814)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x4f3b1948c1c848c1c949a0f449a0f948c1b848c1c248c1b948c1c30e9fe3189f584e41b4263fc248c1b54e41b34d08904c0e8d4b1f814a422349a0f649a0fb48c1bd48c1be189f5a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x542b18052055052056052053052054189f5d052051052052189f500c99a0541b762dc9f72dca03542e232e94990c99a105163b2dc99e0c99a205163c10e6b82cafa2072fb953a08b53a0960c99a305163846d9960723f5281f5e0c99a505163910e6be0723f7281f600c99a405163a0ad1f8032266271ed751928105163e21254551928205163f52d3af5192830516401cc655500f6d500f2a500f2905205a05205b189f53051651051652051653)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x6819153cc5e35f97895f97a5672ada638dbd638dbf5e1f915e1f925e1f99638e075e1f9a638e095c06285b9f635a0d8661863c61863e6085af6619063cc64d65942265948964a168638dc4638dc6629e8a629e8c629e9f638e0c629ea1638e0e5c062a629e9e5a0d8361865e6186606085d81512561512751512655f97a31512745d8db85d8db915125a5e1f855e1f8a5d8e035e1f8b5d8e045c06265b9f615a0d845986375986385885a357073457073656071955872055872155871e55869755869856069055875055875155874e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 6 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 7, 5, 2, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 7, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 7, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x6b1e696a05cb69005a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x7b1e357b1e367a1c1a7b1e397a1c1d7a1c1e7b1e387813347b1e327d9a7c7a1c2f7a1c337594856e934a7b1e2c7a1c167b1e2b79015c79015e7b1e2e7b1e2d7a1c137901597b1e3c7a1c227a1c287b1e3b7b1e447a1c2b7901627c8f077901647b1e427b1e3e7b1e3d7a1c257a1c1f7a1c2679015f780760711490770f4a7613d47613d57589117401247000ee74012373174b7213cc7000f47109157000f36c00096f00086e87816d00836c000a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x818b93818b8f818b91818b94818b90818b92808cf77f88d4808cf57f88d57f88d17e807c7e807b7f88d37e807d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0xa9a865a3684ca845c09353f4a74615a746209f14b489a865a6926f9230ed924e50a5b502a4dc9ea3684e924cefa2a44da1542ca0334a920f659f144189a86388aaac9ea86a88aaad8fc9489d13229ce9169b83629a04d58b025489ae7b99930998168e861ca0979b008401058400fe8282548fc9538fcab08fa71185aacc96e8719528628e8a7594692385aacb9353f89250af91e778900bc78fcfb68e8c148d049e8381f58c84c98b025583818a89ae7489ae728a27f389ae6f89ae7389ae7185a64b88b34588b347861ca2870b0c861c7d85aaca8400fb8381f48282528282af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0xb1076eb1133e998746b2930c6f000bb10755afa101afa102b08058afa100afa103afa0ffaeb437ad819bad8199ad819cad819aac874cab004caa8012)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0xbd678385aaddc06874bc3348bf9f8dbb149ebb144dbea86bbea86cbd67d3bc3346bb145bb9cb2eb9cbe5b9aa4285aae096e874b8286c8e8a739ce92085aadebad3fa92504391e830900bcab9d0478e8c138381fa8b025383818d89ae7889ae768a2a7489ae7089ae7789ae7585a64e88b34688b348861ca3870b0e861c7e85aadc8400fc8381f88282538282b0b62ae1b62ae2b62ae3b62adfb62addb62adeb62ae0b8286bb62adcb6264fb6264eb5245bb72469b5245a900bc8b6350b8e8c12b301fbb301f9b301fab301f883818cb51f8fb51f92b51f90b51f8eb51f91b51f8db4a080b3018eb3018cb3018d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xd0500293542d91e88bcfd42cb9cfee96e84ea02aadb9c9b8ce5c9eb8286a9f14ba89a86789a86689ae7f89ae7e88b34ab5244eb52452b52451b52450b5244fb5244db63503b63502a02aaccd12fcb51f86cc96dacb2102922a2c924bd3924b1ec9a464cae8aba033499f145289a86489ae7ac9a46288b3499eae82b72467b72466b72465b72463b72464b72462ac9312b71f9dc06872c06871bc3347bb149dbb144cc8a862c06918bc3345bb145ab9cae6b9a79b8e8a729ce91cc7048bc604c98b025289ae7dc5274289ae7c861ca5870b0b861c808400ff8282558b02afb62acdb62aceb62accb62acbb62acab6264cb6264bb301f6b301f5b301f4b51f85c493f0c3125ac21aabb3018bb3018a90079d90079b90079ac1019cc1019ac10199),
      (2, 0xa9aa5cd1684d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1372
