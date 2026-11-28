module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case21971 : FaceCase 12 Order12.bounds tab12 where
  index := 21971
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cElh,cgli,dhj,dilK,eLJf,gKjh",12,0x914002014010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x39843,0x35e53,0x4a063,0x46673,0xa5da84,0x65aa94,0x3acc3,0x5ded3,0x84ace4,0xbce2f4,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨20, [8, 23, 19, 10], 2⟩,
    .sector ⟨22, [12, 21, 18, 14], 2⟩]
  tree := .box (.close 1 0x9640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21972 : FaceCase 12 Order12.bounds tab12 where
  index := 21972
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cElh,cgli,dhl,dlK,eLJf,gKjih",12,0x954002014000040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x39843,0x35e53,0x95a064,0x8de674,0xa5da84,0x65aa94,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨20, [8, 23, 19, 10], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 2⟩]
  tree := .box (.close 1 0x9640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21974 : FaceCase 12 Order12.bounds tab12 where
  index := 21974
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cElh,cgli,dhlj,dilK,eJf,gjih",12,0x154002014010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x39843,0x35e53,0x4a063,0x46673,0x149dda85,0xcb4aa95,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨14, [4, 12, 22, 16], 3⟩,
    .fan ⟨14,4,12,22⟩,
    .fan ⟨18,6,16,22⟩,
    .fan ⟨22,18,16,14⟩,
    .fan ⟨22,16,14,12⟩]
  tree := .box (.close 5 0x32b992b832b892b782b6)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21975 : FaceCase 12 Order12.bounds tab12 where
  index := 21975
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cElh,cgli,dhlj,dilK,eLJf,gKjih",12,0x954002014010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x39843,0x35e53,0x4a063,0x46673,0xa5da84,0x65aa94,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨20, [8, 23, 19, 10], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 2⟩]
  tree := .box (.close 1 0x9640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22021 : FaceCase 12 Order12.bounds tab12 where
  index := 22021
  code := ⟨"12 bcd,adef,afgh,aijb,bGkl,blc,cEK,cKi,dhKj,diKL,eGHIJ,eJf",12,0x201402a84010040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x755844,0x6d1e54,0x4a063,0x46673,0x51a83,0xb4e884,0x32a93,0xacae94,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 2⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 4⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 1⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩,
    .fan ⟨18,6,16,21⟩,
    .fan ⟨20,15,17,19⟩]
  tree := .box (.close 8 0x904194a0a460a097609770969074a093)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22024 : FaceCase 12 Order12.bounds tab12 where
  index := 22024
  code := ⟨"12 bcd,adef,afgh,aijb,bGkl,blc,cEKh,cgKi,dhK,dKL,eGHIJ,eJf",12,0x201402a84000040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x39843,0x35e53,0x956064,0x8d2674,0x51a83,0xb4e884,0x32a93,0xacae94,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 3⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 3⟩,
    .sector ⟨20, [8, 13, 15, 17, 19], 4⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩,
    .sector ⟨20, [15, 17, 19, 8, 13], 2⟩,
    .sector ⟨20, [17, 19, 8, 13, 15], 1⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,13,15,17⟩]
  tree := .box (.close 14 0x21a0216021a86198609782a67096a086908660848064a06298609140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22025 : FaceCase 12 Order12.bounds tab12 where
  index := 22025
  code := ⟨"12 bcd,adef,afgh,aijb,bGkl,blc,cEKh,cgKi,dhKj,diKL,eGHIJ,eJf",12,0x201402a84010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x39843,0x35e53,0x4a063,0x46673,0x51a83,0xb4e884,0x32a93,0xacae94,0x3aac3,0x51ed3,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨14, [4, 12, 21, 16], 3⟩,
    .sector ⟨20, [13, 15, 17, 19, 8], 3⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨14,12,21,16⟩,
    .fan ⟨16,21,18,6⟩]
  tree := .box (.close 5 0x32a992a832a892a682a6)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22028 : FaceCase 12 Order12.bounds tab12 where
  index := 22028
  code := ⟨"12 bcd,adef,afgh,aijb,bGkl,blc,cEKh,cgKi,dhj,diKL,eGHJ,eJf",12,0x201402284010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x39843,0x35e53,0x4a063,0x46673,0x51a83,0xb4e884,0x32a93,0xacae94,0x3aac3,0x51ed3,0x84aae4,0xa4e2f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨8, [2, 13, 20, 22], 3⟩,
    .sector ⟨8, [13, 20, 22, 2], 2⟩,
    .sector ⟨10, [2, 22, 4], 2⟩,
    .sector ⟨12, [4, 9, 21, 14], 1⟩,
    .sector ⟨14, [12, 21, 16, 4], 2⟩,
    .sector ⟨18, [6, 16, 21, 23], 2⟩,
    .sector ⟨18, [16, 21, 23, 6], 2⟩,
    .sector ⟨20, [8, 13, 15, 19], 3⟩,
    .sector ⟨20, [13, 15, 19, 8], 2⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,8,13,15⟩]
  tree := .box (.close 16 0x9621921091b861b8b198b186918621a361a232a921a692a461b842a792a69460)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22030 : FaceCase 12 Order12.bounds tab12 where
  index := 22030
  code := ⟨"12 bcd,adef,afgh,aijb,bGkl,blc,cEKh,cgi,dhKj,diKL,eGIJ,eJf",12,0x201402884010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x39843,0x35e53,0x4a063,0x46673,0x51a83,0xb4e884,0x32a93,0xacae94,0x742ac4,0xa45ed4,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨12, [4, 9, 21, 14], 1⟩,
    .sector ⟨12, [4, 9, 21, 14], 2⟩,
    .sector ⟨12, [9, 21, 14, 4], 2⟩,
    .sector ⟨14, [4, 12, 16], 2⟩,
    .sector ⟨16, [14, 21, 18, 6], 2⟩,
    .sector ⟨20, [8, 13, 17, 19], 2⟩,
    .sector ⟨20, [8, 13, 17, 19], 3⟩,
    .sector ⟨20, [13, 17, 19, 8], 2⟩,
    .fan ⟨18,6,16,21⟩]
  tree := .box (.close 15 0x213032a8219682744291619021a3914032a99276946091a8609792a67096)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22364 : FaceCase 12 Order12.bounds tab12 where
  index := 22364
  code := ⟨"12 bcd,adef,afgh,aijb,bHk,blgc,cflh,cgEKi,dhK,dKL,eHIJ,fJg",12,0x205002a04000040404048410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x21edbc8c27,0x1569d1026,0x1e76639237,0x13595d636,0x31443,0x39843,0x2da53,0x35e53,0x956064,0x8d2674,0x51e83,0x3aa93,0x32ca3,0x5dab3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨8, [2, 15, 20], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 9, 21, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨20, [8, 15, 17, 19], 3⟩,
    .sector ⟨20, [15, 17, 19, 8], 2⟩,
    .sector ⟨22, [10, 19, 12], 1⟩,
    .sector ⟨22, [19, 12, 10], 1⟩,
    .fan ⟨4,10,12,14⟩]
  tree := .box (.close 13 0x9054506260919461964195419160961054769175957373519641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22365 : FaceCase 12 Order12.bounds tab12 where
  index := 22365
  code := ⟨"12 bcd,adef,afgh,aijb,bHk,blgc,cflh,cgEKi,dhKj,diKL,eHIJ,fJg",12,0x205002a04010040404048410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x21edbc8c27,0x1569d1026,0x1e76639237,0x13595d636,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0x51e83,0x3aa93,0x32ca3,0x5dab3,0x42ae3,0x522f3,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [4, 12, 9, 21, 16], 2⟩,
    .sector ⟨14, [4, 12, 9, 21, 16], 4⟩,
    .sector ⟨14, [12, 9, 21, 16, 4], 1⟩,
    .sector ⟨14, [12, 9, 21, 16, 4], 3⟩,
    .sector ⟨18, [16, 21, 23, 6], 2⟩,
    .sector ⟨20, [8, 15, 17, 19], 3⟩,
    .sector ⟨22, [19, 12, 10], 1⟩,
    .fan ⟨10,22,12,4⟩,
    .fan ⟨20,8,15,17⟩]
  tree := .box (.close 5 0x81b6b194b482b4629461)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22939 : FaceCase 12 Order12.bounds tab12 where
  index := 22939
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cfJKh,cgKl,dlj,diGe,eGHL,hKi",12,0x850000284012140004040410401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x53271bd1028,0x3cd234,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xa36484,0x9b2a94,0x3aac3,0x51ed3,0x5aae3,0x52ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 2⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 1⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 2⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 2⟩,
    .sector ⟨20, [8, 13, 15, 23], 2⟩,
    .fan ⟨14,4,12,21⟩]
  tree := .box (.close 8 0x70a2a09270929072a05250967094a062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
