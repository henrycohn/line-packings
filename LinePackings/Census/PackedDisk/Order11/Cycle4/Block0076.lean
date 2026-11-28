module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0076

private def images : List Nat := [
  0x28041224d79e33a45ec200c242a928bd840184850006139934c544646b371006121557ce2c200c242804309949a62f5100a908ceac52c0008a119d38a580208ca955f14b2938bd840184854a917b0803090a0004622a4f8a580045ec200c2428041194ca3e2998086131534c5f412080a49e76ae002204a644f3ab80440a8a79e33655938b8803090aa32717100612152a3e2d408c02280c9c5c4018485008232a556bd3112080955e76ae002204aa3cf19b0001188a935e98808612a914bdb2a3e7161006121401100893ced5c2b193da81180450046229914ceae01142451e78cd860088c74d758204603a089368a20806221d55ce2c50082451e78cd800104853cf19b28f945840184850082331527d6080104853251a38d5945ed408c022802219c8836b2552517b5023008a01142332698be92a45ed408c02280231148836b370048230ce5ceb000082332698bd4271810449b4510023308a955e98ba556c102019651100643a938ad80208c8542757b0043098a93eb042040219d48cdaa6c28f9204032cb2751b0408065968e93608100cb281d26c102019659368f8204032cb56c9f040806594043098a946af4008232992ac52e2014c11a159a5d5749b0408065940001048745a75008232a159bd2c1208083aad9acc02204a64a34718001188a84de96008232992abd31010c2522159b5c0229f5409868484893ea4040cc54e8a201f162467122159900e3314022a554098674015928917b4e34994400a746be29051c61466d59520a30c28cdcb2a44c200d49ad31789c6012b38a56d11006729934c68c011d511970921a244aa60288e83004550c27a250a008c988cb74113342ad009e85126022a861351071902012548bdab32040242547b56aa30808cdc919df4510119b1233d64a201f16246711006621517d652a28807c58919c125100f8b123388c022a8c7a633a008a888d36390261006951317a84a200d2a262f69902012127d5ab5008c988d574113a45237314401844019ca62635918801218a7d23380912a980a231c244aaf0122a619f4610119ad23388066510492a0e6008aa1852441c23008a73133ac2546100f8ad2338806651047aa500498403e2b48ce2618049d1f14ac440198853e5581902011d0955ab130c0246927a56f1225520206629e02328812cd0901f45127169c697808aa204c34240ab8c28cdab2a4157184c9c165482ac30a3372ca9,
  0x804419949c5ea30044742ab6c906101107557361006139845469240804321547c66c300448224d7d1402398234aab4c0040314243e5030804341126be8a100c4442ad5cdc0611c6122919a9c40320692e8810080638d05c90201048532919b8d37552c2004682c00230c2449f150082331548be480018e0115138d20008c454a2f6a00620a0eaad3360086131d34aeb00088642a8f8cd84601d554cf140804119cc9a63450044341126be8a2018e309148cd49aba635c1a60118403aaa99e28100c223a155b6487101062aa79a0420190a23233ab8402220672e74651937008a89c69732b00115338d20110c8955af8a80231110ab5737004821a155b5f2010c2522156cdc0000034b166010023388c9c52bac9f56c5020196511804722156c942200c874eab8b0041190a955f16090402a156cdc66d22f9a04032ca093db1408065940230208935ea255b17cd0201965010c262a917c90021854549ed822b27b628100cb2800f6c5020196501102532919b8c0008c464e295b80454848855a779880129914ceae100cc222159adc600904652335b8460118e9aeb040880329106d66e138c0a41656c90610090755734b04601208936af532748b8803090a5008c1225579e20011424426d3bc4401910ab66b708c023a135d5a83100263a69aae02200ca449f56c0440190eab66b8d6137b5023008a84aaf6a0460114030044645335ba51abda81180450086139934c68a1200433a6bab6002184ca452f92804120cc946af50082321527d62c00004119cb8a5840090664a357a8041190a836af9090402a4f3b6b001102929e78d180100c4441b35b902010ce9aead80086139954ce2a65271710061214e0185564d315100c1188aa3e2998184508d0acd2e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 2, 1, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x38a8883053c4164dd8071352058bc08244e5012273209139a0389aa8244e6c182a040c14ef05937102c5de80e27580913900389b481032e0081978040cbb02065c81032e8001494000b5b0005ae8002d70041aea000b61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 1, 0, 0, 1, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x6e17b03416c31906aa8c836c8641ba41e2c3f181a910bc6e3c5258782c3532150d820a4b0f84e6a362226cc1113668889b2c444d942226dd128a9f8889b44444db42226db1113690889b40444d9e2226ce0907bd88029a4301df81a25d60d12e58689754344bae1e2c2f0d12e486897283a22f41602470e85ec068971430161c1602450a84df0543e442a1f26150f920785428482e142050500f0a84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2109b21084d8c8426c43c0d4f1e06a68f03538781aa03c0d551e06a98f03544781aa83c0d522109d41084ea484274e4213a62109d28f036bc781b5a3c0dae1e06d80f036c8781b624213b62109da9084ed0801b36400d9a2006cc900367088386e3c0dcd1e06e7910710c781b9c3c0dd2220e220f03740781ba2221765110bb30885d90442ec6221776128aa08885da8442ee6221774110bb58885da4442ed02217671f0aae8802960301dd81a16d40d0b648685b4c342daa2c186a0d0b638685b20342d941601020d0b618685b083015e41601012109a81084d4c8426a24213541d000e8f0341c8019fa3c0d0820067e0e801987400ce3a00682109cf1084e8084273e4213a10c04d09003600781b12400d7f1d003e8e801f87c23ce180af10c04978f0374c740102390a36),
      (8, 0x220c6511063545830122c1808160c198b060c88426ca421366)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0xdc2f589e36884a3a2426a563128b1609e36764a3a1f2d1fa5928b1485e3712370bd5278da19547c743c53b41e39fa251d1191108a488842244422a242036928b15c8884565041722a8f8d964fd9cb27ed4593f692c9d14958e774aa3e3453527f26a56c941306c9e36744f1b39251d10928e8809a95ae4d4ada25162a128b14c905a76462c2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x251d12928b164c61a8c630d4a278d9c128e888c27e064a2c552511e292888e49441a25c0b0f2e05881702c4cbc19445e0ca02e05209702be4b815f45c0afb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 4, 2, 1, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 4, 2, 1, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0xd42b2a6d155c368aac9b45438da27446d139c3689a71a0273cd013aa6a1593350a829a03f24d01fa2680fd23407ea1a03f28d01faa680fd33407ef9983d38ca1ef0650f26328754194367cca1b06650d00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 4, 2, 1, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 1, 0, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0xe216e86e0b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x13242629d1b184d859726484b92c14da950a7a4905c624433a0fa42647d2133479280a3484d11642608901c143927fa1493f9041ce8810e673f09961f484bcf7222e790a2f3b04dc1d82650ea25c273002d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0xbf165f5e943eaec6ca93c05c0b80b6a5b9a25a984aad6a0654b3268d581434abcbb2558750eac3a88561d44aaca1a9507518a62d91521d51a88a195425dc69e00c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x308ea196a01ecc10be6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x6ba47835d23c5ae91e50845016d99c241d23d20e91eb0748f783a47c41d23da0e91e70418466ca48335d23b9ae91df0311a36a28344004c9da6093cff046d7e9322bec96edf64b7afb25bc7d92df3ec96fdf64b80f8011d7ba4903dd2489ee9242f7491f7a937ab1c9b098e4d86c726c4639362b1c9b1d8e4d8cc726c8639364bc847f4fc7b08d748e7780668b5d23b5b29206d748e369824ebb80189b29208d949056ba47435d23a9ae91d6d748e97686d23ac9911d24b72e925ba73803d39644f1c67454e02d876f0b29375201dba3decdb16446ca48135d2385ae91c4d4506769824d34c1271a60936d304996885c3b3856a99c2aa0cd15b3658021b202fa18e4d82c400f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x941a5ec80b42a1e65df2634be931a5fc940a2a341dbcf8015f911d45488ea2e4024d31f0f738e05cf4643e763454af192a918b48a34503d762614fd1015b6878aa4c3c56861800750b0cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x14b0e70a494804fc6b228c1589452821a185cc5002e2e5e818b3f1ac79ca4724b0fd96787d013948e69ca472cecfd0a7291d937431d9ba18a4d40226641e849b0b259886dd4bcb60a58744d2a0a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x5a48f893a364d6b1b68b491ebd9c2e72c81707630b8f4905c75804d26a647c75323e4af92a1d4c8f86ba04315b0162ac929fd5849a2a817395323d8a8c89bd3c552e9e2b474d016a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2dc17236d910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x3705e63b7403eda25d3aec6ca764364da63fe3d8a017ec580635f0f53ac84fed5031a6a818df5224d1a63a3dd30db0e95a16746d0c7a10637cc2016e60bf673e5e679f2f9fce4570e6c18d730c02d979137ca02656498297190b119187a7c7c20de32161f150837892fd9bc91f261da18304d0b9858ae5c1342ce09a19304d0c181601fbf3d125f52e9ef45f3f7923e2bb92a1dd4a28ae459bf713300)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0076
